module

public import MeynielLog.Ball

/-!
The scalar estimate compares one exponential update with a linear score.
All quantities refer to a single destination. No probabilities are used.
-/

@[expose] public section

open Finset Real
noncomputable section
namespace Pursuit
variable {V : Type} [Fintype V]

def tilt (u g : ℝ) := exp ((u-g)/(8*u))
def price (u p g : ℝ) := p * (tilt u g)^2
def offset (u p g : ℝ) := u * (-price u p g + 2*(√(price u p g) - √u)^2)
def growth (u p g : ℝ) := exp ((9*u-8*p-g)/(4*u))

lemma tangent {r a : ℝ} (hr : 0 ≤ r) :
    -(r * exp a * a) ≤ r - r * exp a := by
  have e := mul_le_mul_of_nonneg_left (add_one_le_exp (-a)) (mul_nonneg hr (exp_pos a).le)
  rw [mul_assoc r (exp a) (exp (-a)), ← exp_add, add_neg_cancel, exp_zero] at e
  linarith

lemma tilt_bound {u : ℝ} (hu : 0 < u) (g : ℝ) :
    (tilt u g)^2 * (g-u) + 4*u*(tilt u g-1)^2 ≤ 4*u*(1-(tilt u g)^2) := by
  let a := (u-g)/(8*u)
  have he : a*(8*u) = u-g := div_mul_cancel₀ _ (by positivity)
  have h := tangent (a := a) (exp_pos a).le
  change (exp a)^2 * (g-u) + 4*u*(exp a-1)^2 ≤ 4*u*(1-(exp a)^2)
  linarith [mul_le_mul_of_nonneg_left h hu.le,congrArg (fun z => z*(exp a)^2) he]

lemma distance {u p : ℝ} (hu : 0 < u) (hp : 0 < p) (g : ℝ) :
    2*u*(√(price u p g) - √u)^2 ≤ 4*(p-u)^2 + 4*u*p*(tilt u g - 1)^2 := by
  have ha : √(price u p g) = √p * tilt u g := by
    rw [price,sqrt_mul hp.le,sqrt_sq (show 0 ≤ tilt u g from (exp_pos _).le)]
  have h1 : u*(√p-√u)^2 ≤ (p-u)^2 := by
    have e : p-u = (√p-√u)*(√p+√u) := by nlinarith [sq_sqrt hp.le,sq_sqrt hu.le]
    rw [e,mul_pow,mul_comm u]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    nlinarith [sq_sqrt hu.le, sqrt_nonneg p, sqrt_nonneg u]
  have h2 : (√p * tilt u g - √u)^2 ≤ 2*(√p-√u)^2 + 2*p*(tilt u g-1)^2 := by
    have h := sq_nonneg ((√p-√u) - √p*(tilt u g-1))
    linarith [congrArg (fun z => z*(tilt u g-1)^2) (sq_sqrt hp.le)]
  rw [ha]
  linarith [mul_le_mul_of_nonneg_left h2 hu.le]

lemma scalar {u p m r : ℝ} (hu : 0 < u) (hp : 0 < p) (hm : 0 < m) (hr : 0 < r)
    (e : r * exp (8*(u-p)/(4*u)) = m*p) (g : ℝ) :
    m * (price u p g * g + offset u p g + 4*(p^2-u^2)) ≤
      4*u*r*(1-growth u p g) := by
  have ht := tangent (a := 8*(u-p)/(4*u)) hr.le
  rw [e] at ht
  have ht' := mul_le_mul_of_nonneg_left ht (show 0 ≤ 4*u by positivity)
  rw [mul_neg, ← mul_assoc, mul_comm (4*u) (m*p), mul_assoc,
    mul_div_cancel₀ _ (show 4*u ≠ 0 by positivity)] at ht'
  have hg : r * growth u p g = m*p*(tilt u g)^2 := by
    rw [← e, mul_assoc, tilt, ← exp_natCast_mul, ← exp_add, growth]
    congr 2
    push_cast
    ring
  have h1 := mul_le_mul_of_nonneg_left (tilt_bound hu g) (mul_pos hm hp).le
  have h2 := mul_le_mul_of_nonneg_left (distance hu hp g) hm.le
  unfold offset
  unfold price at *
  linarith [congrArg (fun z => 4*u*z) hg]
