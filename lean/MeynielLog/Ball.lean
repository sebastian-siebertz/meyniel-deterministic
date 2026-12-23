module

public import MeynielLog.Basic

/-!
Choosing the direction of the next promise. At a maximum of a positive
linear functional on the positive part of the Euclidean unit ball, the
maximizing vector is the normalized vector of coefficients.
-/

@[expose] public section

open Finset Real
noncomputable section
namespace Pursuit
variable {V : Type} [Fintype V]

def Ball (p : V → ℝ) := (∀ j, 0 ≤ p j) ∧ (∑ j, p j ^ 2) ≤ 1

lemma ballCube {p : V → ℝ} (h : Ball p) : Cube p := by
  intro j
  have a := (single_le_sum (f := fun i => p i ^ 2) (fun i _ => sq_nonneg _) (mem_univ j)).trans h.2
  exact ⟨h.1 j,by nlinarith⟩

lemma ballMix {p q : V → ℝ} (hp : Ball p) (hq : Ball q)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (e : a + b = 1) :
    Ball (fun j => a*p j + b*q j) := by
  refine ⟨fun j => (mixCube (ballCube hp) (ballCube hq) ha hb e j).1,?_⟩
  calc
    _ ≤ ∑ j, (a * p j ^ 2 + b * q j ^ 2) := by
      apply sum_le_sum
      intro j _
      have h := mul_nonneg (mul_nonneg ha hb) (sq_nonneg (p j - q j))
      rw [show b = 1-a by linarith] at h ⊢
      linarith
    _ ≤ 1 := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      nlinarith [hp.2,hq.2]

lemma ballRegion : Region (Ball (V := V)) := by
  refine ⟨⟨fun _ => 0, by simp [Ball]⟩,fun _ h => ballCube h,?_,
    fun _ _ h h' _ _ a b e => ballMix h h' a b e⟩
  unfold Ball
  rw [Set.ofPred_and]
  apply IsClosed.inter
  · apply closedAll
    intro j
    exact isClosed_le continuous_const (continuous_apply j)
  · apply isClosed_le _ continuous_const
    fun_prop

lemma direction [Nonempty V] (F : (V → ℝ) → V → ℝ)
    (hc : ∀ j, Continuous fun p => F p j) (hf : ∀ p j, 0 < F p j)
    (a : V → ℝ) (ha : ∀ j, 0 < a j)
    (law : ∀ g b : V → ℝ, ∀ t : ℝ, ∀ j,
      F (fun i => (1-t)*g i + t*b i) j = F g j * exp (t*((g j-b j)/a j))) :
    ∃ (p : V → ℝ) (m : ℝ), 0 < m ∧ (∀ j, 0 < p j) ∧
      (∑ j, p j ^ 2) = 1 ∧ ∀ j, F p j = m * p j := by
  obtain ⟨p,hp,best⟩ := variational ballRegion F hc hf a ha law
  let m := √(∑ j, F p j ^ 2)
  have h : 0 < ∑ j, F p j ^ 2 :=
    sum_pos (fun j _ => pow_pos (hf p j) _) univ_nonempty
  have hm : 0 < m := sqrt_pos.2 h
  have hsq : m^2 = ∑ j, F p j ^ 2 := sq_sqrt h.le
  let q := fun j => F p j / m
  have e : (∑ j, q j ^ 2) = 1 := by
    simp only [q, div_eq_mul_inv, mul_pow, ← sum_mul, inv_pow]
    rw [← hsq,mul_inv_cancel₀ (pow_ne_zero 2 hm.ne')]
  have hq : Ball q := ⟨fun j => (div_pos (hf p j) hm).le,e.le⟩
  have eb : dot (F p) q = m := by
    simp only [dot,q,div_eq_mul_inv,← mul_assoc,← sq,← sum_mul]
    rw [← hsq]
    field_simp
  have b := best q hq
  rw [eb] at b
  have z : (∑ j, (F p j - m * p j)^2) ≤ 0 := by
    simp only [sub_sq, mul_pow, sum_add_distrib, sum_sub_distrib, ← mul_sum]
    have aux : ∑ j, 2 * F p j * (m * p j) = 2*m*dot (F p) p := by
      simp only [dot,mul_sum]
      apply sum_congr rfl
      intros
      ring
    rw [aux,← hsq]
    nlinarith [mul_le_mul_of_nonneg_left hp.2 (sq_nonneg m)]
  have he : ∀ j, F p j = m * p j := by
    intro j
    have := (single_le_sum (f := fun i => (F p i - m*p i)^2)
      (fun i _ => sq_nonneg _) (mem_univ j)).trans z
    nlinarith
  have eq : q = p := by
    funext j
    simp [q, he j, hm.ne']
  rw [eq] at e
  exact ⟨p,m,hm,fun j => by rw [← eq]; exact div_pos (hf p j) hm,e,he⟩
