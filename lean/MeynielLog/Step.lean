module

public import MeynielLog.Pair

/-!
Selecting one destination for a cop. W x j gives the current weight of
the event that the robber is at x when the group arrives and at j at the end.
The same destination b must serve all x and j.
-/

@[expose] public section

open Finset Real
noncomputable section
namespace Pursuit
variable {V : Type} [Fintype V]

lemma action [Nonempty V] {G : Board V} {m : ℕ} (all : ∀ x j, Reach G m x j)
    {u : V → ℝ} (hu : Ball u) (hu' : ∀ j, 0 < u j)
    (W : V → V → ℝ) (hw : ∀ x j, 0 < W x j) :
    ∃ (b : V) (p g : V → V → ℝ), (∀ x, UnitVec (p x)) ∧ (∀ x, Good G m x b (g x)) ∧
      (∑ x, ∑ j, W x j * growth (u j) (p x j) (g x j)) ≤ ∑ x, ∑ j, W x j := by
  let r := fun x j => W x j / (4*u j)
  have hr : ∀ x j, 0 < r x j := fun x j =>
    div_pos (hw x j) (mul_pos (by norm_num) (hu' j))
  have dirs := fun x => direction (V := V)
     (fun p j => r x j * exp (8*(u j-p j)/(4*u j)))
     (by intro j; fun_prop) (fun _ j => mul_pos (hr x j) (exp_pos _))
     (fun j => u j/2) (fun j => half_pos (hu' j))
     (by
       intro g b t j
       rw [mul_assoc, ← exp_add]
       have := hu' j
       congr 2
       field_simp
       ring)
  choose p a ha hpp hpn he using dirs
  have hp : ∀ x, UnitVec (p x) := fun x => ⟨hpp x,hpn x⟩
  have opt := fun x b => variational (goodRegion G m x b)
    (prices u (p x)) (by intro j; unfold prices price tilt; fun_prop)
    (fun _ j => mul_pos (hpp x j) (pow_pos (exp_pos _) _))
    (fun j => 4*u j) (fun j => mul_pos (by norm_num) (hu' j))
    (by
      intro g b t j
      simp only [prices,price,tilt,← exp_natCast_mul]
      rw [mul_assoc, ← exp_add]
      have := hu' j
      congr 2
      push_cast
      field_simp
      ring)
  choose g hgood hbest using opt
  let s := fun x b => score u (p x) (g x b)
  have hpair : ∀ x b, 0 ≤ s x b + s b x := by
    intro x b
    exact pair hu (hp x) (hp b) (goodCube (hgood x b)) (goodCube (hgood b x))
      (exchange (fun j => ⟨mul_nonneg (hpp x j).le (sq_nonneg _), fun _ => all _ j⟩)
        (fun j => ⟨mul_nonneg (hpp b j).le (sq_nonneg _), fun _ => all _ j⟩)
        (hgood x b) (hgood b x) (hbest x b) (hbest b x))
  have someb : ∃ b, 0 ≤ ∑ x, a x * s x b := by
    by_contra! h
    have neg : (∑ b, a b * ∑ x, a x * s x b) < 0 :=
      sum_neg (fun b _ => mul_neg_of_pos_of_neg (ha b) (h b)) univ_nonempty
    simp only [mul_sum] at neg
    have flip := neg
    rw [sum_comm] at flip
    have both := add_neg neg flip
    rw [← sum_add_distrib] at both
    apply (not_lt_of_ge _ both)
    apply sum_nonneg
    intro b _
    rw [← sum_add_distrib]
    apply sum_nonneg
    intro x _
    linarith [mul_nonneg (mul_pos (ha b) (ha x)).le (hpair x b)]
  obtain ⟨b,hb⟩ := someb
  refine ⟨b,p,fun x => g x b,hp,fun x => hgood x b,?_⟩
  rw [← sub_nonneg, ← sum_sub_distrib]
  apply le_trans hb
  apply sum_le_sum
  intro x _
  refine (row (g := g x b) hu hu' (hp x) (ha x) (hr x) (he x)).trans ?_
  rw [← sum_sub_distrib]
  apply sum_le_sum
  intro j _
  have ej : 4*u j*r x j = W x j := mul_div_cancel₀ _ (by have := hu' j; positivity)
  rw [ej,mul_sub,mul_one]
