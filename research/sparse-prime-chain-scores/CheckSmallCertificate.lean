import FrontierCertificate
import Bound2Data

abbrev PrimeChainRow := ℕ × ℕ × ℕ

def certificateRank (rows : List PrimeChainRow) (p q : ℕ) : Option ℕ :=
  (rows.find? (fun row => row.1 == p && row.2.1 == q)).map (·.2.2)

def trialDivisors (n start : ℕ) : ℕ → Bool
  | 0 => true
  | fuel+1 =>
    if start*start > n then true
    else decide (n % start ≠ 0) && trialDivisors n (start+1) fuel

private theorem trialDivisors_iff (n start fuel : ℕ) :
    trialDivisors n start fuel = true ↔
      ∀ d, start ≤ d → d < start+fuel → d*d ≤ n → ¬ d ∣ n := by
  induction fuel generalizing start with
  | zero => simp [trialDivisors]; omega
  | succ fuel ih =>
    by_cases h : start*start > n
    · simp only [trialDivisors, ite_eq_left h, true_iff]
      intro d ge _ le
      have sq := Nat.mul_le_mul ge ge
      omega
    · rw [trialDivisors, ite_eq_right h, Bool.and_eq_true_iff, ih]
      simp only [decide_eq_true_eq, Nat.dvd_iff_mod_eq_zero]
      constructor
      · rintro ⟨hn, hs⟩ d ge lt square
        by_cases eq : d = start
        · simpa [eq] using hn
        · exact hs d (by omega) (by omega) square
      · intro all
        exact ⟨all start le_rfl (by omega) (by omega),
          fun d ge lt sq => all d (by omega) (by omega) sq⟩

def checkPrime (n : ℕ) : Bool := decide (2 ≤ n) && trialDivisors n 2 n

theorem checkPrime_iff (n : ℕ) : checkPrime n = true ↔ Nat.Prime n := by
  rw [checkPrime, Bool.and_eq_true_iff, decide_eq_true_eq, trialDivisors_iff,
    Nat.prime_def_le_sqrt]
  apply and_congr_right
  intro hn
  constructor
  · intro check d hd sqrt
    have sq := Nat.le_sqrt.mp sqrt
    have lt := (Nat.sqrt_lt_self hn)
    exact check d hd (by omega) sq
  · intro prime d hd _ sq
    exact prime d hd (Nat.le_sqrt.mpr sq)

def checkPrimeChainCertificate (rows : List PrimeChainRow) (b upper : ℕ) : Bool :=
  rows.all fun row =>
    let p := row.1
    let q := row.2.1
    let k := row.2.2
    let lower := max (q+1) (2*q-p-b)
    let last := 2*q+b-p
    decide (k ≤ upper) &&
      (List.range (last+1-lower)).all fun offset =>
        let r := lower + offset
        if checkPrime r then
          match certificateRank rows q r with
          | some rank => decide (k+1 ≤ rank)
          | none => false
        else true

private theorem certificateRank_row {rows : List PrimeChainRow} {p q k : ℕ}
    (h : certificateRank rows p q = some k) : (p,q,k) ∈ rows := by
  unfold certificateRank at h
  cases search : rows.find? (fun row => row.1 == p && row.2.1 == q) with
  | none => simp [search] at h
  | some row =>
    obtain ⟨p',q',k'⟩ := row
    have found := List.find?_some search
    simp only [Bool.and_eq_true, beq_iff_eq] at found
    simp only [search, Option.map_some, Option.some.injEq] at h
    obtain ⟨rfl,rfl⟩ := found
    subst k
    exact List.mem_of_find?_eq_some search

theorem primeChain_bound_of_checked_certificate
    {rows : List PrimeChainRow} {b upper : ℕ}
    (verified : checkPrimeChainCertificate rows b upper = true)
    (initial : certificateRank rows 2 3 = some 2)
    {xs : List ℕ} (valid : chain181437 b xs) :
    xs.length ≤ upper := by
  refine primeChain_length_le_of_frontier_certificate b upper (certificateRank rows)
    ⟨2, initial, le_rfl⟩ ?_ ?_ valid
  · intro p q k r lookup step
    rcases step with ⟨_, prime, lowerH, upperH⟩
    have rowOk := List.all_eq_true.mp verified (p,q,k) (certificateRank_row lookup)
    let lower := max (q+1) (2*q-p-b)
    let last := 2*q+b-p
    have inRange : r-lower ∈ List.range (last+1-lower) := by
      simp only [List.mem_range]
      change lower ≤ r at lowerH
      change r ≤ last at upperH
      omega
    have test := List.all_eq_true.mp (Bool.and_eq_true_iff.mp rowOk).2 _ inRange
    have position : lower + (r-lower) = r := by omega
    change (if checkPrime (lower + (r-lower)) then
      match certificateRank rows q (lower+(r-lower)) with
      | some rank => decide (k+1 ≤ rank)
      | none => false
      else true) = true at test
    rw [position, ite_eq_left ((checkPrime_iff r).mpr prime)] at test
    cases lookup' : certificateRank rows q r with
    | none => simp [lookup'] at test
    | some l => exact ⟨l, rfl, by simpa only [lookup', decide_eq_true_eq] using test⟩
  · intro p q k lookup
    have rowOk := List.all_eq_true.mp verified (p,q,k) (certificateRank_row lookup)
    exact decide_eq_true_eq.mp (Bool.and_eq_true_iff.mp rowOk).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem boundTwoCertificate : checkPrimeChainCertificate bound2Rows 2 57 = true := by decide

private lemma verifierNat {n : ℕ} (P : ℕ → Prop)
    (all : ∀ i : Fin n, P i) : ∀ i : ℕ, i < n → P i :=
  fun i h => all ⟨i, h⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem boundTwoAttained : chain181437 2 bound2Witness := by
  refine ⟨⟨bound2Witness.drop 2, rfl⟩, ?_, ?_, ?_⟩
  · intro p hp
    exact (checkPrime_iff p).mp (List.all_eq_true.mp (by decide :
      bound2Witness.all checkPrime = true) p hp)
  · intro i hi
    exact verifierNat (n := bound2Witness.length-1)
      (fun j => bound2Witness.getD j 0 < bound2Witness.getD (j+1) 0)
      (by decide) i (by omega)
  · intro i hi
    exact verifierNat (n := bound2Witness.length-2)
      (fun j => bound2Witness.getD (j+2) 0 + bound2Witness.getD j 0 ≤
          2*bound2Witness.getD (j+1) 0 + 2 ∧
        2*bound2Witness.getD (j+1) 0 ≤ bound2Witness.getD (j+2) 0 +
          bound2Witness.getD j 0 + 2)
      (by decide) i (by omega)

theorem primeChain_bound_two_exact :
    length181437 2 57 ∧ ∀ xs, chain181437 2 xs → xs.length ≤ 57 := by
  refine ⟨⟨bound2Witness,boundTwoAttained,rfl⟩, fun xs chain => ?_⟩
  exact primeChain_bound_of_checked_certificate boundTwoCertificate (by decide) chain

#print axioms primeChain_bound_two_exact
