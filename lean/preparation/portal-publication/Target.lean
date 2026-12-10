import Mathlib

/-- Every proper cut is crossed by an inversion. -/
def Franklin3211342Length.IsSumIndecomposable {n : ℕ} (π : Equiv.Perm (Fin n)) : Prop :=
  ∀ cut : ℕ, 0 < cut → cut < n →
    ∃ i j : Fin n, i.val < cut ∧ cut ≤ j.val ∧ π j < π i

def Franklin3211342Length.Contains321 {n : ℕ} (π : Equiv.Perm (Fin n)) : Prop :=
  ∃ i j k : Fin n, i < j ∧ j < k ∧ π k < π j ∧ π j < π i

def Franklin3211342Length.Contains1342 {n : ℕ} (π : Equiv.Perm (Fin n)) : Prop :=
  ∃ i j k l : Fin n, i < j ∧ j < k ∧ k < l ∧
    π i < π l ∧ π l < π j ∧ π j < π k

noncomputable def Franklin3211342Length.count (n : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun π : Equiv.Perm (Fin n) =>
    0 < n ∧ Franklin3211342Length.IsSumIndecomposable π ∧
      ¬ Franklin3211342Length.Contains321 π ∧
      ¬ Franklin3211342Length.Contains1342 π).card

def wishpool_target_prop : Prop :=
  Filter.Tendsto
    (fun n : ℕ => (Franklin3211342Length.count n : ℝ) / ((n : ℝ) ^ 3 / 6))
    Filter.atTop (nhds (1 : ℝ))
