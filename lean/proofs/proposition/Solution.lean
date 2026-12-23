-- trureturing-ref: ed7705139e2027b78d8804afbffca46c0d5c41bc
import Target
import Bridge

open Filter Franklin3211342Length

theorem wishpool_solution : wishpool_target_prop := by
  have hz : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (nhds 0) :=
    tendsto_natCast_atTop_atTop.inv_tendsto_atTop
  have lim : Tendsto (fun n : ℕ =>
      (1 - (n : ℝ)⁻¹) * (1 - 2 * (n : ℝ)⁻¹) + 6 * ((n : ℝ)⁻¹)^3)
      atTop (nhds 1) := by
    have h₁ : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (nhds 1) := tendsto_const_nhds
    simpa using ((h₁.sub hz).mul (h₁.sub (hz.const_mul 2))).add ((hz.pow 3).const_mul 6)
  apply lim.congr'
  filter_upwards [eventually_ge_atTop 3] with n hn
  have e := Nat.descFactorial_eq_factorial_mul_choose n 3
  norm_num [Nat.descFactorial,Nat.factorial] at e
  have er := congrArg (fun k : ℕ => (k : ℝ)) e
  push_cast [Nat.cast_sub (show 2 ≤ n by omega),Nat.cast_sub (show 1 ≤ n by omega)] at er
  have hp : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  rw [LengthCount.targetCard n (by omega)]
  push_cast
  field_simp
  nlinarith
