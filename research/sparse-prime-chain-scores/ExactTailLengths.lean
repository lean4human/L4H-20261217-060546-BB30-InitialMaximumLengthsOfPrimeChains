import FrontierCertificate

namespace PrimeChainTail

/-- Every legal continuation from an already reached pair of final primes. -/
def Follows (b : ℕ) : ℕ → ℕ → List ℕ → Prop
  | _, _, [] => True
  | p, q, r :: rest => primeChainTransition b p q r ∧ Follows b q r rest


/-- The search may omit a candidate only after checking a proper divisor.
Any missing or wrong divisor keeps the candidate in the exhaustive check. -/
private def properDivisor (r d : ℕ) : Bool :=
  decide (1 < d ∧ d < r ∧ r % d = 0)

private def smallDivisors : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97]

private def additionalDivisors : List (ℕ × ℕ) :=
  [(6005873, 2281),
   (6009217, 673),
   (6009221, 1163),
   (6009229, 1321),
   (6009349, 491),
   (6009389, 397),
   (6009391, 1447),
   (6009403, 373),
   (6012841, 1213),
   (6012871, 191),
   (6012887, 479),
   (6012901, 283),
   (6016333, 103),
   (6016337, 139),
   (6016343, 317),
   (6016349, 881),
   (6016393, 2203),
   (6016397, 157),
   (6019847, 373),
   (6026849, 2357),
   (6026863, 151),
   (6026869, 311),
   (6030377, 181),
   (6030389, 1013),
   (6030407, 101),
   (6033877, 167),
   (6033899, 491),
   (6033913, 109),
   (6037351, 349),
   (6037357, 163),
   (6037379, 239),
   (6040847, 103),
   (6040849, 967),
   (6040883, 1009),
   (6040889, 109),
   (6040907, 149),
   (6040913, 947),
   (6040919, 1069),
   (6044329, 227),
   (6044387, 499),
   (6044393, 347),
   (6044417, 277),
   (6044419, 353),
   (6047893, 211),
   (6047911, 1297),
   (6047917, 1873),
   (6051389, 283),
   (6054859, 311),
   (6054871, 487),
   (6054913, 149)]

private def excluded (r : ℕ) : Bool :=
  (smallDivisors.any (properDivisor r)) ||
    ((additionalDivisors.find? (fun row => row.1 == r)).any (fun row => properDivisor r row.2))

private theorem prime_not_excluded {r : ℕ} (prime : r.Prime) : excluded r = false := by
  have impossible (d : ℕ) : properDivisor r d = false := by
    apply Bool.eq_false_iff.mpr
    intro truth
    obtain ⟨greater, smaller, modZero⟩ := of_decide_eq_true truth
    rcases prime.eq_one_or_self_of_dvd d (Nat.dvd_iff_mod_eq_zero.mpr modZero) with one | self
    · omega
    · omega
  have small : smallDivisors.any (properDivisor r) = false := by
    apply List.any_eq_false.mpr
    intro d _ truth
    simp [impossible d] at truth
  rw [excluded, small, Bool.false_or]
  cases additionalDivisors.find? (fun row => row.1 == r) with
  | none => rfl
  | some row => exact impossible row.2

private def retainedSuccessors (b p q : ℕ) : List ℕ :=
  let first := max (q+1) (2*q-p-b)
  let last := 2*q+b-p
  (List.range' first (last+1-first)).filter (fun r => !excluded r)

private theorem retained_successor_complete {b p q r : ℕ}
    (legal : primeChainTransition b p q r) : r ∈ retainedSuccessors b p q := by
  obtain ⟨_, prime, lower, upper⟩ := legal
  refine List.mem_filter.mpr ⟨List.mem_range'_1.mpr ⟨lower, ?_⟩, ?_⟩
  · omega
  · simpa using prime_not_excluded prime

private def checkWitness (b : ℕ) : ℕ → ℕ → List ℕ → Bool
  | _, _, [] => true
  | p, q, r :: rest =>
    decide (max (q+1) (2*q-p-b) ≤ r ∧ r ≤ 2*q+b-p) && checkWitness b q r rest

private theorem follows_of_checked_witness {b p q : ℕ} {tail : List ℕ}
    (check : checkWitness b p q tail = true) (primes : ∀ r ∈ tail, Nat.Prime r) :
    Follows b p q tail := by
  induction tail generalizing p q with
  | nil => trivial
  | cons r rest ih =>
    have checked := Bool.and_eq_true_iff.mp check
    have bounds : max (q+1) (2*q-p-b) ≤ r ∧ r ≤ 2*q+b-p := of_decide_eq_true checked.1
    exact ⟨⟨by omega, primes r (by simp), bounds⟩,
      ih checked.2 (fun n mem => primes n (List.mem_cons_of_mem r mem))⟩

/-- At depth zero there can be no retained successor. A positive depth
checks every retained successor with one fewer step available. -/
private def checkDepth (b : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, p, q => (retainedSuccessors b p q).isEmpty
  | remaining+1, p, q =>
    (retainedSuccessors b p q).all (fun r => checkDepth b remaining q r)

private theorem length_le_of_checked_depth {b remaining p q : ℕ}
    (checked : checkDepth b remaining p q = true) {tail : List ℕ}
    (path : Follows b p q tail) : tail.length ≤ remaining := by
  induction remaining generalizing p q tail with
  | zero =>
    cases tail with
    | nil => simp
    | cons r rest =>
      have member := retained_successor_complete path.1
      have empty : retainedSuccessors b p q = [] := List.isEmpty_iff.mp checked
      rw [empty] at member
      simp at member
  | succ remaining ih =>
    cases tail with
    | nil => simp
    | cons r rest =>
      have member := retained_successor_complete path.1
      have next := List.all_eq_true.mp checked r member
      exact Nat.succ_le_succ (ih next path.2)

def ExactLength (b p q maximum : ℕ) : Prop :=
  (∀ tail : List ℕ, Follows b p q tail → tail.length ≤ maximum) ∧
  ∃ tail : List ℕ, Follows b p q tail ∧ tail.length = maximum

private theorem exact_of_checks {b p q maximum : ℕ} (tail : List ℕ)
    (depth : checkDepth b maximum p q = true)
    (witness : checkWitness b p q tail = true) (length : tail.length = maximum)
    (primes : ∀ r ∈ tail, r.Prime) : ExactLength b p q maximum :=
  ⟨fun _ valid => length_le_of_checked_depth depth valid, tail,
    follows_of_checked_witness witness primes, length⟩

theorem exact_from_6002273 : ExactLength 8 5998799 6002273 1 := by
  apply exact_of_checks [6005749] (by decide +kernel) (by decide) rfl
  intro r member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  subst r
  norm_num

theorem exact_from_6002383 : ExactLength 8 5998891 6002383 14 := by
  apply exact_of_checks [6005869, 6009359, 6012857, 6016357, 6019861, 6023363, 6026873, 6030379,
     6033883, 6037387, 6040897, 6044399, 6047897, 6051403] (by decide +kernel) (by decide) rfl
  intro r member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

theorem exact_from_6002387 : ExactLength 8 5998891 6002387 3 := by
  apply exact_of_checks [6005891, 6009397, 6012899] (by decide +kernel) (by decide) rfl
  intro r member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl <;> norm_num

theorem exact_from_6002389 : ExactLength 8 5998891 6002389 11 := by
  apply exact_of_checks [6005893, 6009397, 6012893, 6016391, 6019889, 6023383, 6026873, 6030361,
     6033857, 6037349, 6040843] (by decide +kernel) (by decide) rfl
  intro r member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

/-- At an odd pair beyond 2, the even curvature bound and its odd successor
give exactly the same legal continuations. -/
theorem follows_adjacent_iff {b p q : ℕ} {tail : List ℕ}
    (even : b % 2 = 0) (oddP : p % 2 = 1) (oddQ : q % 2 = 1) (beyondTwo : 2 < q) :
    Follows (b+1) p q tail ↔ Follows b p q tail := by
  induction tail generalizing p q with
  | nil => exact Iff.rfl
  | cons r rest ih =>
    constructor
    · rintro ⟨⟨inc, prime, lower, upper⟩, next⟩
      have oddR := prime.eq_two_or_odd.resolve_left (by omega)
      exact ⟨⟨inc, prime, by omega, by omega⟩, (ih oddQ oddR (by omega)).mp next⟩
    · rintro ⟨⟨inc, prime, lower, upper⟩, next⟩
      have oddR := prime.eq_two_or_odd.resolve_left (by omega)
      exact ⟨⟨inc, prime, by omega, by omega⟩, (ih oddQ oddR (by omega)).mpr next⟩

/-- Exact continuation lengths transfer even if the earlier chain used an
exceptional first step at the looser bound. -/
theorem exact_adjacent {b p q limit : ℕ}
    (even : b % 2 = 0) (oddP : p % 2 = 1) (oddQ : q % 2 = 1) (beyondTwo : 2 < q)
    (exactLength : ExactLength b p q limit) : ExactLength (b+1) p q limit := by
  obtain ⟨upper, tail, path, length⟩ := exactLength
  refine ⟨fun tail next => upper tail ((follows_adjacent_iff even oddP oddQ beyondTwo).mp next),
    tail, (follows_adjacent_iff even oddP oddQ beyondTwo).mpr path, length⟩

/-- The suffix of an admitted chain follows the transition rule after the
chosen final pair. Empty suffixes require no transition. -/
theorem follows_drop {b : ℕ} {xs : List ℕ} (valid : chain181437 b xs) (i : ℕ) :
    Follows b (xs.getD i 0) (xs.getD (i+1) 0) (xs.drop (i+2)) := by
  by_cases hasNext : i+2 < xs.length
  · rw [List.drop_eq_getElem_cons hasNext]
    have step := primeChain_transition valid hasNext
    rw [List.getD_eq_getElem _ _ hasNext] at step
    have rest := follows_drop valid (i+1)
    rw [show i+1+1 = i+2 by omega, List.getD_eq_getElem _ _ hasNext] at rest
    exact ⟨step, by simpa [Nat.add_assoc] using rest⟩
  · rw [List.drop_eq_nil_of_le (by omega)]
    trivial
termination_by xs.length - (i+2)
decreasing_by omega

theorem length_le_at_index {b i maximum : ℕ} {xs : List ℕ} (valid : chain181437 b xs)
    (exactLength : ExactLength b (xs.getD i 0) (xs.getD (i+1) 0) maximum) :
    xs.length ≤ i+2+maximum := by
  have upper := exactLength.1 _ (follows_drop valid i)
  rw [List.length_drop] at upper
  omega

theorem exact_bound_nine :
    ExactLength 9 5998799 6002273 1 ∧ ExactLength 9 5998891 6002383 14 ∧
    ExactLength 9 5998891 6002387 3 ∧ ExactLength 9 5998891 6002389 11 :=
  ⟨exact_adjacent (by decide) (by decide) (by decide) (by decide) exact_from_6002273,
    exact_adjacent (by decide) (by decide) (by decide) (by decide) exact_from_6002383,
    exact_adjacent (by decide) (by decide) (by decide) (by decide) exact_from_6002387,
    exact_adjacent (by decide) (by decide) (by decide) (by decide) exact_from_6002389⟩

end PrimeChainTail

#print axioms PrimeChainTail.exact_from_6002273
#print axioms PrimeChainTail.exact_from_6002383
#print axioms PrimeChainTail.exact_from_6002387
#print axioms PrimeChainTail.exact_from_6002389
#print axioms PrimeChainTail.exact_adjacent
#print axioms PrimeChainTail.length_le_at_index
#print axioms PrimeChainTail.exact_bound_nine
