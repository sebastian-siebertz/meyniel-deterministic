module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr

/-!
One cop and two starting orders. A vector g gives a guarantee for each
possible destination. A nonnegative test w states how much we care about
each of them. The lemma polar exchanges the roles of the two players.
-/

@[expose] public section

open Finset Real
noncomputable section
namespace Pursuit
variable {V : Type} [Fintype V]

def dot (u v : V → ℝ) := ∑ j, u j * v j
def Cube (g : V → ℝ) := ∀ j, 0 ≤ g j ∧ g j ≤ 1

structure Region (P : (V → ℝ) → Prop) : Prop where
  inhabited : ∃ g, P g
  cube : ∀ g, P g → Cube g
  closed : IsClosed {g | P g}
  convex : ∀ g h, P g → P h → ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
    P (fun j => a*g j + b*h j)

theorem closedAll {α : Type} [TopologicalSpace α] {ι : Sort*} {P : ι → α → Prop}
    (h : ∀ i, IsClosed {x | P i x}) : IsClosed {x | ∀ i, P i x} := by
  rw [show {x | ∀ i, P i x} = ⋂ i, {x | P i x} by ext; simp]
  exact isClosed_iInter h

omit [Fintype V] in
lemma closedCube : IsClosed {g : V → ℝ | Cube g} := by
  unfold Cube
  apply closedAll
  intro j
  exact (isClosed_le continuous_const (continuous_apply j)).inter
    (isClosed_le (continuous_apply j) continuous_const)

omit [Fintype V] in
lemma mixCube {g h : V → ℝ} (hg : Cube g) (hh : Cube h)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (e : a + b = 1) :
    Cube (fun j => a*g j + b*h j) := by
  intro j
  exact ⟨add_nonneg (mul_nonneg ha (hg j).1) (mul_nonneg hb (hh j).1),
    by nlinarith [(hg j).2,(hh j).2]⟩

structure Board (V : Type) where
  step : V → V → Prop
  stay : ∀ x, step x x

variable (G : Board V)

def Reach : ℕ → V → V → Prop
  | 0, x, j => x = j
  | n+1, x, j => ∃ y, G.step x y ∧ Reach n y j

/-- Dual description of the one-cop profiles, tested against nonnegative prices. -/
def Good : ℕ → V → V → (V → ℝ) → Prop
  | 0, x, b, g => Cube g ∧ (x ≠ b → g x ≤ 0)
  | m+1, x, b, g => Cube g ∧ ∀ y, G.step x y →
      ∀ w : V → ℝ, (∀ j, 0 ≤ w j ∧ (w j ≠ 0 → Reach G m y j)) → ∀ d : ℝ, 0 < d →
      (∀ c, G.step b c → ∀ f, Good m y c f → dot w f ≤ d) → dot w g ≤ d

variable {G}
lemma goodCube {m : ℕ} {x b : V} {g} (h : Good G m x b g) : Cube g := by
  cases m <;> rw [Good] at h <;> exact h.1

lemma goodRegion (G : Board V) (m : ℕ) (x b : V) : Region (Good G m x b) := by
  constructor
  · refine ⟨fun _ => 0, ?_⟩
    cases m <;> rw [Good] <;> refine ⟨by simp [Cube], ?_⟩
    · simp
    · intro _ _ _ _ d hd _
      simpa [dot] using hd.le
  · exact fun _ h => goodCube h
  · cases m <;> simp only [Good, Set.ofPred_and] <;> apply IsClosed.inter closedCube
    · apply closedAll
      intro
      exact isClosed_le (continuous_apply _) continuous_const
    · iterate 7 (apply closedAll; intro _)
      apply isClosed_le _ continuous_const
      unfold dot
      fun_prop
  · intro g h hg hh a b' ha hb e
    have hc := mixCube (goodCube hg) (goodCube hh) ha hb e
    cases m <;> rw [Good] at hg hh ⊢ <;> refine ⟨hc, ?_⟩
    · intro ne
      nlinarith [hg.2 ne,hh.2 ne]
    · intro y hy w hw d hd hd'
      have l := hg.2 y hy w hw d hd hd'
      have r := hh.2 y hy w hw d hd hd'
      calc
        _ = a * dot w g + b' * dot w h := by
          simp only [dot, mul_sum, ← sum_add_distrib]
          apply sum_congr rfl
          intros
          ring
        _ ≤ _ := by nlinarith [mul_nonneg ha (sub_nonneg.mpr l),
          mul_nonneg hb (sub_nonneg.mpr r), congrArg (fun z : ℝ => z*d) e]


lemma hit [DecidableEq V] (G : Board V) (m : ℕ) (x b j : V) (r : Reach G m b j) :
    Good G m x b (fun z => if z = j then 1 else 0) := by
  have hc : Cube (fun z => if z = j then 1 else 0) := by intro z; dsimp; split <;> simp
  induction m generalizing x b with
  | zero =>
    rw [Reach] at r
    subst j
    rw [Good]
    exact ⟨hc,fun ne => by simp [ne]⟩
  | succ m ih =>
    rw [Reach] at r
    obtain ⟨c,hc',r⟩ := r
    rw [Good]
    exact ⟨hc, fun y _ _ _ _ _ h => h c hc' _ (ih y c r)⟩

/-- An upper bound for every response in one order yields a guarantee
in the opposite order. The cap at one takes care of unreachable vertices. -/
lemma polar (G : Board V) (m : ℕ) (x b : V) (w : V → ℝ)
    (hw : ∀ j, 0 ≤ w j ∧ (w j ≠ 0 → Reach G m b j))
    (d : ℝ) (hd : 0 < d) (cap : ∀ f, Good G m b x f → dot w f ≤ d) :
    Good G m x b (fun j => min 1 (w j / d)) := by
  classical
  have hc : Cube (fun j => min 1 (w j / d)) :=
    fun j => ⟨le_min zero_le_one (div_nonneg (hw j).1 hd.le),min_le_left _ _⟩
  induction m generalizing x b w d with
  | zero =>
    rw [Good]
    refine ⟨hc,fun ne => ?_⟩
    have e : w x = 0 := by
      by_contra h
      have := (hw x).2 h
      rw [Reach] at this
      exact ne this.symm
    simp [e]
  | succ m ih =>
    rw [Good]
    refine ⟨hc,?_⟩
    intro y hy t ht e he ub
    have ht' : ∀ j, w j ≠ 0 → t j ≤ e := by
      intro j hj
      have r := (hw j).2 hj
      rw [Reach] at r
      obtain ⟨c,hc',r⟩ := r
      simpa [dot] using ub c hc' _ (hit G m y c j r)
    have h' : Good G (m+1) b x (fun j => min 1 (t j / e)) := by
      rw [Good]
      refine ⟨fun j => ⟨le_min zero_le_one (div_nonneg (ht j).1 he.le),min_le_left _ _⟩,?_⟩
      intro c hbc _ _ _ _ H
      exact H y hy _ (ih c y t ht e he (ub c hbc)
        (fun j => ⟨le_min zero_le_one (div_nonneg (ht j).1 he.le),min_le_left _ _⟩))
    apply le_of_mul_le_mul_left _ hd
    apply le_trans _ (mul_le_mul_of_nonneg_right (cap _ h') he.le)
    simp only [dot, mul_sum, sum_mul]
    apply sum_le_sum
    intro j _
    by_cases hwj : w j = 0
    · simp [hwj]
    rw [min_eq_right ((div_le_one he).mpr (ht' j hwj))]
    calc
      _ ≤ d * (t j * (w j / d)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (min_le_right _ _) (ht j).1) hd.le
      _ = _ := by field_simp

/-- Compare optimal replies to two different sets of weights. -/
lemma exchange {G : Board V} {m : ℕ} {x b : V} {w t f g : V → ℝ}
    (hw : ∀ j, 0 ≤ w j ∧ (w j ≠ 0 → Reach G m x j))
    (ht : ∀ j, 0 ≤ t j ∧ (t j ≠ 0 → Reach G m b j))
    (hf : Good G m x b f) (hg : Good G m b x g)
    (bf : ∀ h, Good G m x b h → dot w h ≤ dot w f)
    (bg : ∀ h, Good G m b x h → dot t h ≤ dot t g) :
    dot w t ≤ dot w f * dot t g := by
  classical
  have hf0 : 0 ≤ dot w f := sum_nonneg fun j _ => mul_nonneg (hw j).1 ((goodCube hf) j).1
  have hg0 : 0 ≤ dot t g := sum_nonneg fun j _ => mul_nonneg (ht j).1 ((goodCube hg) j).1
  by_cases z : dot t g = 0
  · rw [z,mul_zero]
    apply sum_nonpos
    intro j _
    by_cases e : w j = 0
    · simp [e]
    have h : t j ≤ dot t g := by simpa [dot] using bg _ (hit G m b x j ((hw j).2 e))
    exact mul_nonpos_of_nonneg_of_nonpos (hw j).1 (h.trans z.le)
  have hp := lt_of_le_of_ne hg0 (Ne.symm z)
  apply le_trans _ (mul_le_mul_of_nonneg_right (bf _ (polar G m x b t ht _ hp bg)) hg0)
  rw [dot, dot, sum_mul]
  apply sum_le_sum
  intro j _
  by_cases e : w j = 0
  · simp [e]
  have h : t j ≤ dot t g := by simpa [dot] using bg _ (hit G m b x j ((hw j).2 e))
  rw [min_eq_right ((div_le_one hp).mpr h), mul_assoc, div_mul_cancel₀ _ hp.ne']

omit [Fintype V] in
lemma Region.compact {P : (V → ℝ) → Prop} (hp : Region P) :
    IsCompact {g | P g} := by
  apply IsCompact.of_isClosed_subset
    (isCompact_univ_pi (s := fun _ : V => Set.Icc (0:ℝ) 1) (fun _ => isCompact_Icc)) hp.closed
  exact fun g hg j _ => hp.cube _ hg j

lemma bestLinear {P : (V → ℝ) → Prop} (hp : Region P) (w : V → ℝ) :
    ∃ g, P g ∧ ∀ h, P h → dot w h ≤ dot w g := by
  obtain ⟨g,hg,b⟩ := hp.compact.exists_isMaxOn hp.inhabited
    (f := dot w) (by unfold dot; fun_prop)
  exact ⟨g,hg,fun h hh => b hh⟩

lemma expUpper {x : ℝ} (h : x ≤ 1/2) : exp x ≤ 1 + x + 2*x^2 := by
  have e := mul_le_mul_of_nonneg_left (add_one_le_exp (-x)) (exp_pos x).le
  rw [← exp_add, add_neg_cancel, exp_zero] at e
  apply le_of_mul_le_mul_left _ (show 0 < 1-x by linarith)
  nlinarith [mul_nonneg (sq_nonneg x) (show 0 ≤ 1-2*x by linarith)]

/-- A direct first-order test at a minimum of a sum of exponentials.
    This proof only uses compactness, convexity and an elementary remainder bound. -/
lemma variational {P : (V → ℝ) → Prop} (h : Region P)
    (F : (V → ℝ) → V → ℝ) (hc : ∀ j, Continuous fun g => F g j)
    (hf : ∀ g j, 0 < F g j) (a : V → ℝ) (ha : ∀ j, 0 < a j)
    (law : ∀ g b : V → ℝ, ∀ t : ℝ, ∀ j,
      F (fun i => (1-t)*g i + t*b i) j = F g j * exp (t*((g j-b j)/a j))) :
    ∃ g, P g ∧ ∀ b, P b → dot (F g) b ≤ dot (F g) g := by
  let f := fun g => ∑ j, a j * F g j
  have cont : Continuous f := by unfold f; fun_prop
  obtain ⟨g,hg,best⟩ := h.compact.exists_isMinOn h.inhabited cont.continuousOn
  refine ⟨g,hg,?_⟩
  intro b hb
  by_contra! contra
  let D := dot (F g) b - dot (F g) g
  have hd : 0 < D := sub_pos.mpr contra
  let z := fun j => (g j-b j)/a j
  let M := ∑ j, |z j|
  let C := ∑ j, 2 * a j * F g j * (z j)^2
  have hm : 0 ≤ M := sum_nonneg fun _ _ => abs_nonneg _
  have hn : 0 ≤ C := sum_nonneg fun j _ =>
    mul_nonneg (mul_pos (mul_pos (by norm_num) (ha j)) (hf g j)).le (sq_nonneg _)
  let t := min (1/(2*(M+1))) (D/(C+1))
  have ht : 0 < t := by unfold t; positivity
  have l : t * (2*(M+1)) ≤ 1 := (le_div_iff₀ (by positivity)).mp (min_le_left _ _)
  have r : t * (C+1) ≤ D := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have et : ∀ j, t * z j ≤ 1/2 := by
    intro j
    have hh : z j ≤ M := (le_abs_self _).trans
      (single_le_sum (f := fun i => |z i|) (fun _ _ => abs_nonneg _) (mem_univ j))
    nlinarith
  let x := fun i => (1-t)*g i + t*b i
  have hx : P x := h.convex _ _ hg hb _ _ (by nlinarith) ht.le (by ring)
  have small : f x ≤ f g - t*D + t^2*C := by
    simp only [f, D, dot, C, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    apply sum_le_sum
    intro j _
    unfold x
    rw [law]
    have ez : a j * z j = g j-b j := mul_div_cancel₀ _ (ha j).ne'
    have h1 := mul_le_mul_of_nonneg_left (expUpper (et j)) (mul_pos (ha j) (hf g j)).le
    linarith [congrArg (fun y => t * F g j * y) ez]
  have opt : f g ≤ f x := best hx
  nlinarith [mul_le_mul_of_nonneg_left r ht.le, sq_pos_of_pos ht]
