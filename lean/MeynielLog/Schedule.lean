module

public import MeynielLog.Play

/-!
Combining groups. The reserve R is the desired coefficient of the current
vector u. Each group leaves a smaller coefficient S for the next group.
The total number of cops is bounded by telescoping the differences R - S.
-/

@[expose] public section

open Finset Real
noncomputable section
namespace Pursuit
variable {V : Type} [Fintype V]

def tailCost (h : ℕ) (R : ℝ) := R * exp (-(h:ℝ)/17)

lemma schedule {L R : ℝ} (hl : 0 ≤ L) (hr : 0 ≤ R) :
    ∃ (k : ℕ) (S : ℝ), 0 ≤ S ∧ (k:ℝ)+S ≤ R+153*(L+1) ∧
      (∀ h, tailCost h S ≤ tailCost (h+1) R) ∧
      ∀ u v c : ℝ, 0 ≤ u → 0 ≤ c → (9*k-8*L)*u ≤ c+8*k*v → R*u ≤ c+S*v := by
  let k := ⌈R/9 + 16*(L+1)⌉₊
  let S := min (16/17*R) (8*k)
  have hlo : R/9 + 16*(L+1) ≤ k := Nat.le_ceil _
  have hhi : (k:ℝ) < R/9 + 16*(L+1) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hs : 0 ≤ S := le_min (by positivity) (by positivity)
  refine ⟨k,S,hs,by linarith [min_le_right (16/17*R) ((8:ℝ)*k)],?_,?_⟩
  · intro h
    have e : S ≤ R * exp (-1/17) := by
      apply le_trans (min_le_left _ _)
      nlinarith [mul_le_mul_of_nonneg_left (add_one_le_exp (-1/17)) hr]
    unfold tailCost
    apply (mul_le_mul_of_nonneg_right e (exp_pos _).le).trans
    rw [mul_assoc, ← exp_add]
    push_cast
    exact le_of_eq (by congr 2; ring)
  · intro u v c hu hc h
    unfold S
    by_cases z : 16/17*R ≤ 8*k
    · rw [min_eq_left z]
      have h' : (17/2*k)*u ≤ c+8*k*v := by
        exact le_trans (mul_le_mul_of_nonneg_right (by linarith) hu) h
      by_cases a : u ≤ (16/17)*v
      · nlinarith
      · linarith [mul_nonneg (show 0 ≤ (17/2*k)-R by linarith)
          (show 0 ≤ u-(16/17)*v by linarith)]
    · rw [min_eq_right (le_of_not_ge z)]
      exact le_trans (mul_le_mul_of_nonneg_right (by linarith) hu) h

omit [Fintype V] in
lemma longer {G : Board V} {d : ℕ} (h : ∀ x j, Reach G d x j) (m : ℕ) :
    ∀ x j, Reach G (d+m) x j := by
  induction m with
  | zero => exact h
  | succ m ih => intro x j; rw [← Nat.add_assoc,Reach]; exact ⟨x,G.stay x,ih x j⟩

def rounds (d h : ℕ) := d + h*d

/-- A surviving play pays for the promised rewards of all later groups.
    The price w is chosen before the next group starts walking. -/
def Reserve (G : Board V) (o : V) (d h N : ℕ) (R : ℝ) : Prop :=
  ∀ (x : V) (bs : List V) (q w u : V → ℝ),
    Guard G (rounds d h) x bs q → (∀ j, 0 ≤ w j) → Positive u →
    Escape G (rounds d h) x (bs ++ List.replicate N o) →
    ∃ j, w j * exp (R*u j) ≤ dot w q * exp (tailCost h R)

lemma last {G : Board V} (o : V) (d : ℕ) {R : ℝ} (hr : 0 ≤ R) :
    Reserve G o d 0 0 R := by
  intro x bs q w u hq hw hu loss
  simp only [rounds,zero_mul,add_zero,List.replicate_zero] at hq loss
  obtain ⟨y,cs,r,v,hg,esc,hv,agree,le⟩ := travel (m := 0) (d := d)
    (a := []) (b := []) (G := G) (x := x) (q := q) (bs := bs) .nil
    (by simpa using hq) hw (by simpa using loss)
  simp only [List.append_nil,Escape] at esc
  have sub : v y * r y ≤ dot v r :=
    single_le_sum (f := fun j => v j*r j) (fun j _ => mul_nonneg (hv j) (hg.nonneg j)) (mem_univ y)
  rw [finish hg esc,mul_one,(agree y (by rw [Reach])).2] at sub
  refine ⟨y,mul_le_mul (sub.trans le) (exp_le_exp.mpr ?_) (exp_pos _).le
    ((hw y).trans (sub.trans le))⟩
  simpa [tailCost] using mul_le_of_le_one_right hr (ballCube hu.1 y).2

theorem stages [Nonempty V] {G : Board V} (o : V) {d : ℕ} (all : ∀ x j, Reach G d x j)
    (h : ℕ) {R : ℝ} (hr : 0 ≤ R) :
    ∃ N : ℕ, (N:ℝ) ≤ R + h * (153*(log (Fintype.card V)+1)) ∧ Reserve G o d h N R := by
  induction h generalizing R with
  | zero => exact ⟨0,by simpa using hr,last o d hr⟩
  | succ h ih =>
    have hl := log_nonneg (show (1:ℝ) ≤ Fintype.card V by exact_mod_cast Fintype.card_pos)
    obtain ⟨k,S,hs,hk,htail,pay⟩ := schedule hl hr
    obtain ⟨N,hn,res⟩ := ih hs
    refine ⟨k+N,by push_cast; linarith,?_⟩
    intro x bs q w u hq hw hu esc
    have H : ∀ x j, Reach G (rounds d h) x j := longer all (h*d)
    obtain ⟨team,v,f,c,len,hv,hf,hc,earn⟩ := batch H hu k
    have e : rounds d (h+1) = rounds d h + d := by rw [rounds,rounds,Nat.succ_mul,Nat.add_assoc]
    rw [e] at hq esc
    have move := fromHome all o (team ++ List.replicate N o)
    rw [List.length_append,len,List.length_replicate] at move
    obtain ⟨y,cs,r,v',hg,loss,_,eq,cost⟩ := travel move hq hw esc
    have eqw : v' = w := funext fun j => (eq j (H y j)).2
    subst v'
    rw [← List.append_assoc] at loss
    let W := fun j => w j * exp (c y j)
    have Wp : ∀ j, 0 ≤ W j := fun j => mul_nonneg (hw j) (exp_pos _).le
    obtain ⟨j,hj⟩ := res y _ _ W (v y) (combine hg (hf y)) Wp (hv y) loss
    have cst : dot W (fun z => r z * f y z) ≤ dot w r := by
      apply sum_le_sum
      intro z _
      calc
        _ ≤ W z * (r z * exp (-c y z)) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hc y z).2 (hg.nonneg z)) (Wp z)
        _ = w z * r z := by
          unfold W
          rw [mul_mul_mul_comm,← exp_add,add_neg_cancel,exp_zero,mul_one]
    refine ⟨j,le_trans ?_ (hj.trans ?_)⟩
    · unfold W
      rw [mul_assoc, ← exp_add]
      exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
        (pay _ _ _ (hu.1.1 j) (hc y j).1 (earn y j))) (hw j)
    · exact mul_le_mul (cst.trans cost) (exp_le_exp.mpr (htail h)) (exp_pos _).le
        (sum_nonneg fun z _ => mul_nonneg (hw z) (hq.nonneg z))
