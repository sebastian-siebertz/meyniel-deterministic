module

public import MeynielLog.Bound
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
The usual visible game on a finite simple graph, and its cop number.
A team is a list so that several cops may occupy the same vertex. The
initial list is chosen before the starting position of the robber.
-/

@[expose] public section

open Finset Real
noncomputable section
namespace Pursuit
variable {V : Type} [Fintype V]

def board (G : SimpleGraph V) : Board V where
  step x y := x = y ∨ G.Adj x y
  stay _ := Or.inl rfl

/-- At each turn capture is tested before and after the cops move.
    The robber can see their new positions before responding. -/
def CatchesWithin (G : SimpleGraph V) : ℕ → List V → V → Prop
  | 0, cs, x => x ∈ cs
  | t+1, cs, x => x ∈ cs ∨ ∃ ds, List.Forall₂ (board G).step cs ds ∧
      (x ∈ ds ∨ ∀ y, (board G).step x y → CatchesWithin G t ds y)

def WinsWith (G : SimpleGraph V) (k : ℕ) :=
  ∃ cs : List V, cs.length = k ∧ ∀ x, ∃ t, CatchesWithin G t cs x

def copNumber (G : SimpleGraph V) := sInf {k | WinsWith G k}

omit [Fintype V] in
lemma ordinary {G : SimpleGraph V} {cs : List V} {m : ℕ} {x : V}
    (h : ¬ Escape (board G) m x cs) : CatchesWithin G (m+1) cs x := by
  classical
  have wait : List.Forall₂ (board G).step cs cs := by
    clear h
    induction cs with
    | nil => exact .nil
    | cons b _ ih => exact .cons ((board G).stay b) ih
  rw [CatchesWithin]
  refine Or.inr ⟨cs,wait,?_⟩
  clear wait
  induction m generalizing cs x with
  | zero =>
    rw [Escape,not_not] at h
    exact Or.inl h
  | succ t ih =>
    rw [Escape] at h
    refine Or.inr ?_
    intro y hy
    rw [CatchesWithin]
    right
    by_contra hn
    apply h
    refine ⟨y,hy,?_⟩
    intro ds legal
    by_contra he
    exact hn ⟨ds,legal,ih he⟩

omit [Fintype V] in
lemma canWalk {G : SimpleGraph V} {x y : V} (p : G.Walk x y) :
    Reach (board G) p.length x y := by
  induction p with
  | nil => exact by simp [Reach]
  | cons h _ ih => rw [SimpleGraph.Walk.length_cons,Reach]; exact ⟨_,Or.inr h,ih⟩

lemma commonTime {G : SimpleGraph V} (hc : G.Connected) :
    ∃ d, ∀ x j, Reach (board G) d x j := by
  classical
  let p := fun x j => (hc.preconnected x j).some
  let f := fun z : V × V => (p z.1 z.2).length
  refine ⟨univ.sup f,?_⟩
  intro x j
  have h : (p x j).length ≤ univ.sup f := le_sup (f := f) (mem_univ (x,j))
  obtain ⟨t,e⟩ := Nat.exists_eq_add_of_le h
  rw [e]
  clear e
  induction t with
  | zero => exact canWalk _
  | succ n ih =>
    rw [← Nat.add_assoc,Reach]
    exact ⟨x,(board G).stay _,ih⟩

theorem winningTeam (G : SimpleGraph V) (hc : G.Connected) :
    ∃ k : ℕ, WinsWith G k ∧ (k:ℝ) ≤ √(Fintype.card V : ℝ) * log (Fintype.card V)
        + 11000 * (log (Fintype.card V) + 1)^2 := by
  let : Nonempty V := hc.nonempty
  obtain ⟨d,h⟩ := commonTime hc
  let o : V := Classical.arbitrary V
  obtain ⟨N,m,cost,win⟩ := boardBound o h
  exact ⟨N,⟨List.replicate N o,List.length_replicate,fun x => ⟨m+1,ordinary (win x)⟩⟩,cost⟩

/-- Theorem 1 with an explicit constant in the lower-order term. -/
theorem meyniel_logarithmic (G : SimpleGraph V) (hc : G.Connected)
    (hn : 2 ≤ Fintype.card V) :
    (copNumber G : ℝ) ≤ √(Fintype.card V : ℝ) * log (Fintype.card V)
        + 99000 * (log (Fintype.card V))^2 := by
  obtain ⟨k,win,hk⟩ := winningTeam G hc
  have hk' : copNumber G ≤ k := Nat.sInf_le (s := {t | WinsWith G t}) win
  apply (Nat.cast_le.mpr hk').trans
  apply hk.trans
  set n := (Fintype.card V : ℝ)
  have h : (2:ℝ) ≤ n := by unfold n; exact_mod_cast hn
  have hp : 0 < n := by linarith
  have hi : n⁻¹ ≤ 1/2 := by simpa only [one_div] using one_div_le_one_div_of_le (by norm_num) h
  have l := log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [log_inv] at l
  have hl : 1/2 ≤ log n := by linarith
  nlinarith
#print axioms Pursuit.winningTeam
#print axioms Pursuit.meyniel_logarithmic
