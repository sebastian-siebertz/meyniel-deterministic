module

public import MeynielLog.Scalar

/-!
The exchange lemma bounds the product of two linear scores. Taking their
sum makes it possible to cancel the square root errors from both orders.
-/

@[expose] public section

open Finset Real
noncomputable section
namespace Pursuit
variable {V : Type} [Fintype V]

def prices (u p g : V → ℝ) (j : V) := price (u j) (p j) (g j)
def score (u p g : V → ℝ) := dot (prices u p g) g + ∑ j, offset (u j) (p j) (g j)

structure UnitVec (u : V → ℝ) : Prop where
  pos : ∀ j, 0 < u j
  unit : ∑ j, u j ^ 2 = 1

lemma UnitVec.ball {u : V → ℝ} (h : UnitVec u) : Ball u :=
  ⟨fun j => (h.pos j).le,h.unit.le⟩

lemma pair {u p q f g : V → ℝ} (hu : Ball u) (hp : UnitVec p) (hq : UnitVec q)
    (hf : Cube f) (hg : Cube g)
    (sw : dot (prices u p f) (prices u q g) ≤
      dot (prices u p f) f * dot (prices u q g) g) :
    0 ≤ score u p f + score u q g := by
  let w := prices u p f
  let t := prices u q g
  have hw : ∀ j, 0 ≤ w j := fun j => mul_nonneg (hp.pos j).le (sq_nonneg _)
  have ht : ∀ j, 0 ≤ t j := fun j => mul_nonneg (hq.pos j).le (sq_nonneg _)
  have ha : 0 ≤ dot w f := sum_nonneg fun j _ => mul_nonneg (hw j) (hf j).1
  have hb : 0 ≤ dot t g := sum_nonneg fun j _ => mul_nonneg (ht j) (hg j).1
  let z := fun j => √(w j) * √(t j)
  have hc : dot u z ^ 2 ≤ dot w f * dot t g := by
    refine le_trans (sum_mul_sq_le_sq_mul_sq univ u z) (le_trans ?_ sw)
    have ez : (∑ j, z j ^ 2) = dot w t := by
      apply sum_congr rfl
      intro j _
      simp only [z, mul_pow, sq_sqrt (hw j), sq_sqrt (ht j)]
    rw [ez]
    exact mul_le_of_le_one_left (sum_nonneg fun j _ => mul_nonneg (hw j) (ht j)) hu.2
  have lin : 2*dot u z ≤ dot w f + dot t g := by
    nlinarith [sq_nonneg (dot w f - dot t g)]
  have hs : 0 ≤ ∑ j, (2*(u j*z j) + offset (u j) (p j) (f j) + offset (u j) (q j) (g j)) := by
    apply sum_nonneg
    intro j _
    have ee : ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b →
        2*(c*(√a*√b)) + c*(-a+2*(√a-√c)^2) + c*(-b+2*(√b-√c)^2)
        = c*(√a + √b - 2*√c)^2 := by
      intro a b c h1 h2
      linarith [congrArg (fun z => c*z) (sq_sqrt h1),congrArg (fun z => c*z) (sq_sqrt h2)]
    exact (ee _ _ _ (hw j) (ht j)).symm ▸ (mul_nonneg (hu.1 j) (sq_nonneg _))
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum] at hs
  unfold score
  change 0 ≤ 2*dot u z + _ + _ at hs
  change 2*dot u z ≤ dot (prices u p f) f + dot (prices u q g) g at lin
  linarith

lemma row {u p r g : V → ℝ} {a : ℝ}
    (hu : Ball u) (hu' : ∀ j, 0 < u j) (hp : UnitVec p)
    (ha : 0 < a) (hr : ∀ j, 0 < r j)
    (e : ∀ j, r j * exp (8*(u j-p j)/(4*u j)) = a*p j) :
    a * score u p g ≤ ∑ j, 4*u j*r j*(1-growth (u j) (p j) (g j)) := by
  have z := sum_le_sum (s := univ) (fun j _ => scalar (hu' j) (hp.pos j) ha (hr j) (e j) (g j))
  simp only [← mul_sum, sum_add_distrib, sum_sub_distrib,hp.unit] at z
  exact le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (sub_nonneg.mpr hu.2))) ha.le) z
