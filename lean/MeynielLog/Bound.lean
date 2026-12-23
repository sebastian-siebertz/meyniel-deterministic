module

public import MeynielLog.Schedule

/-!
Initial and final estimates. Start with the uniform unit vector and a
reserve of sqrt(n) times ln(n) plus one. The final remainder is smaller
than the contribution of the extra one.
-/

@[expose] public section

open Finset Real
noncomputable section
namespace Pursuit
variable {V : Type} [Fintype V]

lemma endEstimate {n : ℝ} (hn : 1 ≤ n) :
    ∃ (h : ℕ) (R : ℝ), 0 ≤ R ∧
      R+h*(153*(log n+1)) ≤ √n*log n+11000*(log n+1)^2 ∧
      n*exp (tailCost h R) < exp (R*(√n)⁻¹) := by
  let R := √n*log n + 1
  let h := ⌈68*(log n+1)⌉₊
  have hn0 : 0 < n := by linarith
  have l := log_nonneg hn
  have sr := one_le_sqrt.mpr hn
  have sp := sqrt_pos.2 hn0
  have sn : √n ≤ n := sqrt_le_iff.mpr ⟨hn0.le,by nlinarith⟩
  have rp : 0 < R := by unfold R; positivity
  have rn : R ≤ n^2 := by
    unfold R
    nlinarith [mul_le_mul sn (log_le_sub_one_of_pos hn0) l hn0.le]
  have h1 : (h:ℝ) < 68*(log n+1)+1 := Nat.ceil_lt_add_one (by positivity)
  have h2 : 68*(log n+1) ≤ h := Nat.le_ceil _
  refine ⟨h,R,rp.le,?_,?_⟩
  · unfold R
    nlinarith [mul_le_mul_of_nonneg_right h1.le (show 0 ≤ log n + 1 by linarith)]
  · have et : exp (-(h:ℝ)/17) < (n^3)⁻¹ := by
      have hh : -(h:ℝ)/17 < -log (n^3) := by
        rw [log_pow]
        push_cast
        linarith
      simpa only [exp_neg, exp_log (pow_pos hn0 3)] using exp_lt_exp.mpr hh
    have ts : tailCost h R < n⁻¹ := by
      unfold tailCost
      calc
        _ < n^2 * (n^3)⁻¹ := lt_of_lt_of_le (mul_lt_mul_of_pos_left et rp) (mul_le_mul_of_nonneg_right rn (by positivity))
        _ = _ := by field_simp
    calc
      _ = exp (log n + tailCost h R) := by rw [exp_add,exp_log hn0]
      _ < _ := by
        apply exp_lt_exp.mpr
        have i : n⁻¹ ≤ (√n)⁻¹ := by simpa only [one_div] using one_div_le_one_div_of_le sp sn
        have a : R*(√n)⁻¹ = log n + (√n)⁻¹ := by unfold R; field_simp
        rw [a]
        linarith

theorem boardBound [Nonempty V] {G : Board V} (o : V) {d : ℕ} (all : ∀ x j, Reach G d x j) :
    ∃ N m : ℕ, (N:ℝ) ≤ √(Fintype.card V : ℝ)*log (Fintype.card V) +
        11000*(log (Fintype.card V)+1)^2 ∧
      ∀ x, ¬ Escape G m x (List.replicate N o) := by
  let n : ℝ := Fintype.card V
  have hn : 1 ≤ n := by unfold n; exact_mod_cast Fintype.card_pos
  have hn0 : 0 < n := by linarith
  obtain ⟨h,R,hr,hn',ht⟩ := endEstimate hn
  obtain ⟨N,cost,res⟩ := stages o all h hr
  refine ⟨N,rounds d h,cost.trans hn',?_⟩
  intro x hx
  have hu : Positive (fun _ : V => (√n)⁻¹) := by
    have hp : 0 < (√n)⁻¹ := by positivity
    refine ⟨⟨fun _ => hp.le,?_⟩,fun _ => hp⟩
    rw [sum_const,card_univ,nsmul_eq_mul,inv_pow,sq_sqrt hn0.le]
    exact (mul_inv_cancel₀ hn0.ne').le
  obtain ⟨j,hj⟩ := res x [] (fun _ => 1) (fun _ => 1) _ .nil
    (fun _ => zero_le_one) hu (by simpa using hx)
  exact (not_le_of_gt ht) (by simpa [dot,n] using hj)
