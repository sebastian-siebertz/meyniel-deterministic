module

public import MeynielLog.Step

/-!
A group of k cops is chosen one cop at a time. The total weight of the
n squared pairs never increases. Taking the natural logarithm bounds the
loss for every pair at once.
-/

@[expose] public section

open Finset Real
noncomputable section
namespace Pursuit
variable {V : Type} [Fintype V]

inductive Guard (G : Board V) (m : ℕ) (x : V) : List V → (V → ℝ) → Prop
  | nil : Guard G m x [] (fun _ => 1)
  | cons {bs q b g} : Good G m x b g → Guard G m x bs q →
      Guard G m x (b::bs) (fun j => (1-g j)*q j)

lemma Guard.nonneg {G : Board V} {m : ℕ} {x : V} {bs q} (h : Guard G m x bs q) :
    ∀ j, 0 ≤ q j := by
  induction h with
  | nil => exact fun _ => zero_le_one
  | cons hg _ ih =>
    exact fun j => mul_nonneg (sub_nonneg.mpr ((goodCube hg) j).2) (ih j)

def Positive (u : V → ℝ) := Ball u ∧ ∀ j, 0 < u j

def bet (k : ℕ) (u v c : ℝ) := exp ((9*k*u-8*k*v-c)/(4*u))

lemma pack [Nonempty V] {G : Board V} {m : ℕ} (all : ∀ x j, Reach G m x j)
    {u : V → ℝ} (hu : Positive u) (k : ℕ) (W : V → V → ℝ) (hw : ∀ x j, 0 < W x j) :
    ∃ (bs : List V) (v q c : V → V → ℝ), bs.length = k ∧
      (∀ x, Positive (v x)) ∧ (∀ x, Guard G m x bs (q x)) ∧
      (∀ x j, 0 ≤ c x j ∧ q x j ≤ exp (-c x j)) ∧
      (∑ x, ∑ j, W x j * bet k (u j) (v x j) (c x j)) ≤ ∑ x, ∑ j, W x j := by
  induction k generalizing W with
  | zero =>
    exact ⟨[],fun _ => u,fun _ _ => 1,fun _ _ => 0,rfl,
      fun _ => hu,fun _ => .nil,by simp,by simp [bet]⟩
  | succ k ih =>
    obtain ⟨b,p,g,hp,hg,hW⟩ := action all hu.1 hu.2 W hw
    obtain ⟨bs,v,q,c,hl,hv,hq,hc,hs⟩ := ih
      (fun x j => W x j * growth (u j) (p x j) (g x j))
      (fun x j => mul_pos (hw x j) (exp_pos _))
    let v' := fun x j => (1/((k:ℝ)+1))*p x j + (k/((k:ℝ)+1))*v x j
    refine ⟨b::bs,v',fun x j => (1-g x j)*q x j,fun x j => g x j + c x j,
      by simp [hl],?_,fun x => .cons (hg x) (hq x),?_,?_⟩
    · intro x
      have a : (0:ℝ) < 1 / ((k:ℝ)+1) := by positivity
      have d : (0:ℝ) ≤ k / ((k:ℝ)+1) := by positivity
      refine ⟨ballMix (hp x).ball (hv x).1 a.le d (by field_simp; ring), ?_⟩
      exact fun j => add_pos_of_pos_of_nonneg (mul_pos a ((hp x).pos j))
        (mul_nonneg d ((hv x).1.1 j))
    · intro x j
      refine ⟨add_nonneg ((goodCube (hg x)) j).1 (hc x j).1,?_⟩
      rw [neg_add, exp_add]
      exact mul_le_mul (by linarith [add_one_le_exp (-(g x j))]) (hc x j).2
        ((hq x).nonneg j) (exp_pos _).le
    · apply le_trans _ (hs.trans hW)
      apply sum_le_sum
      intro x _
      apply sum_le_sum
      intro j _
      rw [mul_assoc, growth, bet, bet, ← exp_add]
      have := hu.2 j
      apply le_of_eq
      congr 2
      unfold v'
      push_cast
      field_simp
      ring

lemma batch [Nonempty V] {G : Board V} {m : ℕ} (all : ∀ x j, Reach G m x j)
    {u : V → ℝ} (hu : Positive u) (k : ℕ) :
    ∃ (bs : List V) (v q c : V → V → ℝ), bs.length = k ∧
      (∀ x, Positive (v x)) ∧ (∀ x, Guard G m x bs (q x)) ∧
      (∀ x j, 0 ≤ c x j ∧ q x j ≤ exp (-c x j)) ∧
      ∀ x j, (9*k-8*log (Fintype.card V))*u j ≤ c x j + 8*k*v x j := by
  obtain ⟨bs,v,q,c,hl,hv,hq,hc,hs⟩ := pack all hu k (fun _ _ => 1) (by intros; norm_num)
  refine ⟨bs,v,q,c,hl,hv,hq,hc,?_⟩
  intro x j
  simp only [one_mul, sum_const, card_univ, nsmul_eq_mul, mul_one] at hs
  have nn : ∀ x j, 0 ≤ bet k (u j) (v x j) (c x j) := fun _ _ => (exp_pos _).le
  have ht := ((single_le_sum (s := univ) (f := fun z => bet k (u z) (v x z) (c x z))
    (fun z _ => nn x z) (mem_univ j)).trans (single_le_sum
    (f := fun y => ∑ z, bet k (u z) (v y z) (c y z))
    (fun y _ => sum_nonneg fun z _ => nn y z) (mem_univ x))).trans hs
  unfold bet at ht
  have h := log_le_log (exp_pos _) ht
  rw [log_exp, ← sq,log_pow] at h
  push_cast at h
  have := (div_le_iff₀ (mul_pos (by norm_num) (hu.2 j))).mp h
  linarith
