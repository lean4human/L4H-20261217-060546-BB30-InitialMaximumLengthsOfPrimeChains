import CheckSmallCertificate

def primeChainSuccessors (b p q : ℕ) : List ℕ :=
  let first := max (q+1) (2*q-p-b)
  let last := 2*q+b-p
  (List.range' first (last+1-first)).filter checkPrime

theorem primeChainSuccessors_complete {b p q r : ℕ}
    (step : primeChainTransition b p q r) : r ∈ primeChainSuccessors b p q := by
  obtain ⟨_, prime, first, last⟩ := step
  refine List.mem_filter.mpr ⟨List.mem_range'_1.mpr ⟨first, ?_⟩, (checkPrime_iff r).mpr prime⟩
  omega

private def checkSparseRow (rank : ℕ → ℕ → Option ℕ) (b upper p q score : ℕ)
    (checkUnscored : ℕ → Bool) : Bool :=
  decide (score ≤ upper) && (primeChainSuccessors b p q).all fun r =>
    match rank q r with
    | some next => decide (score + 1 ≤ next)
    | none => checkUnscored r

def checkSparseRank (rank : ℕ → ℕ → Option ℕ) (b upper : ℕ) :
    ℕ → ℕ → ℕ → ℕ → Bool
  | 0, p, q, score => checkSparseRow rank b upper p q score fun _ => false
  | fuel+1, p, q, score => checkSparseRow rank b upper p q score fun r =>
    checkSparseRank rank b upper fuel q r (score+1)

private theorem checkedSparseRank_le {rank : ℕ → ℕ → Option ℕ}
    {b upper fuel p q score : ℕ} (verified : checkSparseRank rank b upper fuel p q score = true) :
    score ≤ upper := by
  cases fuel <;> exact of_decide_eq_true (Bool.and_eq_true_iff.mp verified).1

private theorem checkedSparseRank_next {rank : ℕ → ℕ → Option ℕ}
    {b upper fuel p q r score : ℕ} (verified : checkSparseRank rank b upper fuel p q score = true)
    (step : primeChainTransition b p q r) :
    (∃ next, rank q r = some next ∧ score+1 ≤ next) ∨
      ∃ nextFuel, checkSparseRank rank b upper nextFuel q r (score+1) = true := by
  have member := primeChainSuccessors_complete step
  cases fuel with
  | zero =>
    have row := List.all_eq_true.mp (Bool.and_eq_true_iff.mp verified).2 r member
    cases found : rank q r with
    | none => simp [found] at row
    | some next => exact Or.inl ⟨next, rfl, by simpa [found] using row⟩
  | succ fuel =>
    have row := List.all_eq_true.mp (Bool.and_eq_true_iff.mp verified).2 r member
    cases found : rank q r with
    | none => exact Or.inr ⟨fuel, by simpa [found] using row⟩
    | some next => exact Or.inl ⟨next, rfl, by simpa [found] using row⟩

theorem primeChain_length_le_of_sparse_rank_from
    (rank : ℕ → ℕ → Option ℕ) (b upper : ℕ)
    (entries : ∀ {p q score}, rank p q = some score →
      ∃ fuel, checkSparseRank rank b upper fuel p q score = true)
    {xs : List ℕ} (valid : chain181437 b xs) {start fuel score : ℕ}
    (inRange : start+1 < xs.length) (lengthAtStart : start+2 ≤ score)
    (startChecked : checkSparseRank rank b upper fuel
      (xs.getD start 0) (xs.getD (start+1) 0) score = true) : xs.length ≤ upper := by
  have prefixBound : ∀ offset, start+offset+1 < xs.length → ∃ f k, start+offset+2 ≤ k ∧
      checkSparseRank rank b upper f (xs.getD (start+offset) 0)
        (xs.getD (start+offset+1) 0) k = true := by
    intro offset
    induction offset with
    | zero =>
        intro _
        exact ⟨fuel, score, lengthAtStart, startChecked⟩
    | succ offset ih =>
        intro subsequent
        obtain ⟨firstFuel, firstScore, lower, verified⟩ := ih (by omega)
        have transition := primeChain_transition valid (i := start+offset) (by omega)
        rcases checkedSparseRank_next verified transition with
          ⟨next, found, growth⟩ | ⟨nextFuel, verifiedNext⟩
        · obtain ⟨nextFuel, verifiedNext⟩ := entries found
          exact ⟨nextFuel, next, by omega, verifiedNext⟩
        · exact ⟨nextFuel, firstScore+1, by omega, verifiedNext⟩
  obtain ⟨_, _, lower, verified⟩ := prefixBound (xs.length-(start+2)) (by omega)
  exact (show xs.length ≤ _ by omega).trans (checkedSparseRank_le verified)

theorem primeChain_length_le_of_sparse_rank_certificate
    (rank : ℕ → ℕ → Option ℕ) (b upper : ℕ)
    (initial : ∃ score, rank 2 3 = some score ∧ 2 ≤ score)
    (entries : ∀ {p q score}, rank p q = some score →
      ∃ fuel, checkSparseRank rank b upper fuel p q score = true)
    {xs : List ℕ} (valid : chain181437 b xs) : xs.length ≤ upper := by
  obtain ⟨tail, rfl⟩ := valid.1
  obtain ⟨score, found, scoreBound⟩ := initial
  obtain ⟨fuel, verified⟩ := entries found
  exact primeChain_length_le_of_sparse_rank_from rank b upper entries valid
    (start := 0) (by simp) scoreBound verified

private def boundOneRank (p q : ℕ) : Option ℕ :=
  if p = 2 ∧ q = 3 then some 2 else
  if p = 3 ∧ q = 5 then some 3 else none

example : checkSparseRank boundOneRank 1 4 0 3 5 3 = false := by decide

example {xs : List ℕ} (valid : chain181437 1 xs) : xs.length ≤ 4 := by
  apply primeChain_length_le_of_sparse_rank_certificate boundOneRank 1 4 ⟨2, rfl, le_rfl⟩ _ valid
  intro p q score found
  unfold boundOneRank at found
  split at found
  · rename_i atRoot
    obtain ⟨rfl, rfl⟩ := atRoot
    simp only [Option.some.injEq] at found
    subst score
    exact ⟨0, by decide⟩
  · split at found
    · rename_i atJoin
      obtain ⟨rfl, rfl⟩ := atJoin
      simp only [Option.some.injEq] at found
      subst score
      exact ⟨1, by decide⟩
    · contradiction

#print axioms primeChain_length_le_of_sparse_rank_certificate
