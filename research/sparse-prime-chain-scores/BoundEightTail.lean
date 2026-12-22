import SparseRankCertificate
import FastTreeCertificate

def boundEightTailTree : FastRankTree :=
  .node
  (.node
    (.node
      (.node
        (.node
          (.empty)
          (5998799, 6002273, 8227)
          (.empty))
        (5998891, 6002383, 8227)
        (.empty))
      (5998891, 6002387, 8227)
      (.node
        (.empty)
        (5998891, 6002389, 8227)
        (.empty)))
    (6005891, 6009397, 8229)
    (.node
      (.node
        (.empty)
        (6012857, 6016357, 8231)
        (.empty))
      (6016357, 6019861, 8232)
      (.node
        (.empty)
        (6023383, 6026873, 8234)
        (.empty))))
  (6026873, 6030379, 8235)
  (.node
    (.node
      (.node
        (.empty)
        (6026873, 6030383, 8235)
        (.empty))
      (6033893, 6037399, 8237)
      (.node
        (.empty)
        (6037399, 6040897, 8238)
        (.empty)))
    (6037399, 6040901, 8238)
    (.node
      (.node
        (.empty)
        (6040897, 6044399, 8239)
        (.empty))
      (6040901, 6044399, 8239)
      (.node
        (.empty)
        (6044399, 6047897, 8240)
        (.empty))))

def boundEightTailRank (p q : ℕ) : Option ℕ :=
  boundEightTailTree.rank p q

theorem boundEightTail_checked :
    ∀ {p q score}, boundEightTailRank p q = some score →
      ∃ fuel, checkSparseRank boundEightTailRank 8 8241 fuel p q score = true := by
  intro p q score found
  have h : boundEightTailTree.rows.all (fun row =>
      checkSparseRank boundEightTailRank 8 8241 7 row.1 row.2.1 row.2.2) = true := by
    decide +kernel
  exact ⟨7, List.all_eq_true.mp h _ (FastRankTree.entry_of_rank found)⟩

def boundEightTailEntrances : List (ℕ × ℕ) := [(5998799, 6002273), (5998891, 6002383), (5998891, 6002387), (5998891, 6002389)]

theorem boundEightTail_entranceScore {p q : ℕ} (listed : (p,q) ∈ boundEightTailEntrances) :
    boundEightTailRank p q = some 8227 := by
  have h : boundEightTailEntrances.all (fun pair =>
      boundEightTailRank pair.1 pair.2 == some 8227) = true := by decide
  exact beq_iff_eq.mp (List.all_eq_true.mp h (p,q) listed)

theorem boundEightTail_length_le {xs : List ℕ} (valid : chain181437 8 xs)
    {i : ℕ} (inRange : i + 1 < xs.length) (initialLength : i + 2 ≤ 8227)
    (atEntrance : (xs.getD i 0, xs.getD (i + 1) 0) ∈ boundEightTailEntrances) :
    xs.length ≤ 8241 := by
  obtain ⟨fuel, verified⟩ := boundEightTail_checked (boundEightTail_entranceScore atEntrance)
  exact primeChain_length_le_of_sparse_rank_from boundEightTailRank 8 8241 boundEightTail_checked
    valid inRange initialLength verified

#print axioms boundEightTail_length_le
