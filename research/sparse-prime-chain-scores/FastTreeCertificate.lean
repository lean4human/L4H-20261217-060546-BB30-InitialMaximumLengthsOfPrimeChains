import CheckSmallCertificate

inductive FastRankTree where
  | empty
  | node (left : FastRankTree) (row : PrimeChainRow) (right : FastRankTree)

def FastRankTree.rows : FastRankTree → List PrimeChainRow
  | .empty => []
  | .node left row right => left.rows ++ (row :: right.rows)

def FastRankTree.rank (p q : ℕ) : FastRankTree → Option ℕ
  | .empty => none
  | .node left row right =>
    if p < row.1 ∨ p = row.1 ∧ q < row.2.1 then left.rank p q
    else if p = row.1 ∧ q = row.2.1 then some row.2.2
    else right.rank p q

theorem FastRankTree.entry_of_rank {tree : FastRankTree} {p q k : ℕ}
    (lookup : tree.rank p q = some k) : (p,q,k) ∈ tree.rows := by
  induction tree with
  | empty => simp [FastRankTree.rank] at lookup
  | node left row right leftIH rightIH =>
    simp only [FastRankTree.rows, List.mem_append, List.mem_cons]
    unfold FastRankTree.rank at lookup
    split at lookup
    · exact Or.inl (leftIH lookup)
    · split at lookup
      · rename_i same
        obtain ⟨rfl,rfl⟩ := same
        simp only [Option.some.injEq] at lookup
        exact Or.inr (Or.inl (Prod.ext rfl (Prod.ext rfl lookup.symm)))
      · exact Or.inr (Or.inr (rightIH lookup))

def checkPrimeChainRowFast (rank : ℕ → ℕ → Option ℕ) (b upper : ℕ)
    (row : PrimeChainRow) : Bool :=
  let p := row.1
  let q := row.2.1
  let k := row.2.2
  let lower := max (q+1) (2*q-p-b)
  let largest := 2*q+b-p
  decide (k ≤ upper) &&
    (List.range (largest+1-lower)).all fun offset =>
      let r := lower + offset
      if 7 < r ∧ (r % 2 = 0 ∨ r % 3 = 0 ∨ r % 5 = 0 ∨ r % 7 = 0) then
        !checkPrime r
      else
        match rank q r with
        | some length => decide (k+1 ≤ length)
        | none => !checkPrime r

def FastRankTree.check (rank : ℕ → ℕ → Option ℕ) (b upper : ℕ) : FastRankTree → Bool
  | .empty => true
  | .node left row right => left.check rank b upper &&
      checkPrimeChainRowFast rank b upper row && right.check rank b upper

theorem FastRankTree.check_row {tree : FastRankTree} {row : PrimeChainRow}
    {rank : ℕ → ℕ → Option ℕ} {b upper : ℕ}
    (h : tree.check rank b upper = true) (mem : row ∈ tree.rows) :
    checkPrimeChainRowFast rank b upper row = true := by
  induction tree with
  | empty => simp [FastRankTree.rows] at mem
  | node left current right leftIH rightIH =>
    simp only [FastRankTree.rows, List.mem_append, List.mem_cons] at mem
    simp only [FastRankTree.check, Bool.and_eq_true_iff] at h
    rcases mem with inLeft | rfl | inRight
    · exact leftIH h.1.1 inLeft
    · exact h.1.2
    · exact rightIH h.2 inRight

theorem FastRankTree.bounds_chains {tree : FastRankTree} {b upper : ℕ}
    (verified : tree.check (fun p q => tree.rank p q) b upper = true)
    (initial : tree.rank 2 3 = some 2) {xs : List ℕ} (valid : chain181437 b xs) :
    xs.length ≤ upper := by
  refine primeChain_length_le_of_frontier_certificate b upper (fun p q => tree.rank p q)
    ⟨2, initial, le_rfl⟩ ?_ ?_ valid
  · intro p q k r lookup step
    rcases step with ⟨_, prime, hLow, hHigh⟩
    have rowOk := FastRankTree.check_row verified (FastRankTree.entry_of_rank lookup)
    let lower := max (q+1) (2*q-p-b)
    let largest := 2*q+b-p
    have inRange : r-lower ∈ List.range (largest+1-lower) := by
      simp only [List.mem_range]
      change lower ≤ r at hLow
      change r ≤ largest at hHigh
      omega
    have test := List.all_eq_true.mp (Bool.and_eq_true_iff.mp rowOk).2 _ inRange
    have position : max (q+1) (2*q-p-b) + (r-lower) = r := by
      change lower + (r-lower) = r
      omega
    simp only [position, (checkPrime_iff r).mpr prime, Bool.not_true] at test
    split at test
    · contradiction
    · cases lookup' : tree.rank q r with
      | none => simp [lookup'] at test
      | some l => exact ⟨l, rfl, by simpa only [lookup', decide_eq_true_eq] using test⟩
  · intro p q k lookup
    exact decide_eq_true_eq.mp (Bool.and_eq_true_iff.mp
      (FastRankTree.check_row verified (FastRankTree.entry_of_rank lookup))).1
