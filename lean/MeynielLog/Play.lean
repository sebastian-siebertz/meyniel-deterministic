module

public import MeynielLog.Batch

/-!
Turning the one-cop inequalities into actual legal moves. Each cop moves
with the other factors held fixed. Thus a single product can be controlled
by deterministic choices even when all cops see the same robber.
-/

@[expose] public section

open Finset Real
noncomputable section
namespace Pursuit
variable {V : Type} [Fintype V]

lemma response {G : Board V} {m : ℕ} {x y b : V} {g : V → ℝ} (hg : Good G (m+1) x b g)
    (hy : G.step x y) (w : V → ℝ) (hw : ∀ j, 0 ≤ w j ∧ (w j ≠ 0 → Reach G m y j)) :
    ∃ c f, G.step b c ∧ Good G m y c f ∧ dot w g ≤ dot w f := by
  classical
  choose h hh hm using fun c => bestLinear (goodRegion G m y c) w
  obtain ⟨c,hc,top⟩ := exists_max_image (univ.filter (G.step b)) (fun c => dot w (h c))
    ⟨b,mem_filter.mpr ⟨mem_univ _,G.stay b⟩⟩
  refine ⟨c,h c,(mem_filter.mp hc).2,hh c,?_⟩
  rw [Good] at hg
  apply le_of_forall_pos_le_add
  intro ε hε
  have hn : 0 ≤ dot w (h c) :=
    sum_nonneg fun j _ => mul_nonneg (hw j).1 ((goodCube (hh c)) j).1
  apply hg.2 y hy w hw _ (add_pos_of_nonneg_of_pos hn hε)
  exact fun z hz f hf => le_add_of_le_of_nonneg
    ((hm z f hf).trans (top z (mem_filter.mpr ⟨mem_univ _,hz⟩))) hε.le

lemma advance {G : Board V} {m : ℕ} {x y : V} {bs q} (hq : Guard G (m+1) x bs q)
    (hy : G.step x y) (w : V → ℝ) (hw : ∀ j, 0 ≤ w j ∧ (w j ≠ 0 → Reach G m y j)) :
    ∃ cs r, List.Forall₂ G.step bs cs ∧ Guard G m y cs r ∧ dot w r ≤ dot w q := by
  induction hq generalizing w with
  | nil => exact ⟨[],_,.nil,.nil,le_rfl⟩
  | @cons bs q b g hg hq ih =>
    obtain ⟨c,f,hbc,hf,ht⟩ := response hg hy (fun j => w j*q j)
      (fun j => ⟨mul_nonneg (hw j).1 (hq.nonneg j),
        fun h => (hw j).2 (left_ne_zero_of_mul h)⟩)
    obtain ⟨cs,r,hcs,hr,hd⟩ := ih (fun j => w j*(1-f j))
      (fun j => ⟨mul_nonneg (hw j).1 (sub_nonneg.mpr ((goodCube hf) j).2),
        fun h => (hw j).2 (left_ne_zero_of_mul h)⟩)
    refine ⟨c::cs,_,.cons hbc hcs,.cons hf hr,?_⟩
    unfold dot at *
    have id : ∀ a z : V → ℝ, (∑ j, w j*((1-a j)*z j)) =
        (∑ j, w j*z j) - ∑ j, w j*z j*a j := by
      intro a z
      rw [← sum_sub_distrib]
      apply sum_congr rfl
      intros
      ring
    simp only [mul_assoc] at hd
    rw [id f q] at hd
    rw [id g q]
    exact hd.trans (sub_le_sub_left ht _)

lemma combine {G : Board V} {m : ℕ} {x : V} {bs cs q r}
    (hq : Guard G m x bs q) (hr : Guard G m x cs r) :
    Guard G m x (bs ++ cs) (fun j => q j * r j) := by
  induction hq with
  | nil => simpa using hr
  | cons hg _ ih =>
    simp only [List.cons_append,mul_assoc]
    exact .cons hg ih

lemma finish {G : Board V} {x : V} {bs q} (hq : Guard G 0 x bs q)
    (miss : x ∉ bs) : q x = 1 := by
  induction hq with
  | nil => rfl
  | @cons bs q b g hg hq ih =>
    simp only [List.mem_cons,not_or] at miss
    rw [Good] at hg
    dsimp only
    rw [le_antisymm (hg.2 miss.1) (hg.1 x).1,ih miss.2]
    norm_num

/-- In this auxiliary game the robber moves first and need only
    avoid the cops at the very last instant. -/
def Escape (G : Board V) : ℕ → V → List V → Prop
  | 0, x, bs => x ∉ bs
  | m+1, x, bs => ∃ y, G.step x y ∧
    ∀ cs, List.Forall₂ G.step bs cs → Escape G m y cs

omit [Fintype V] in
lemma joinSteps {G : Board V} {a b c d : List V} (h : List.Forall₂ G.step a b)
    (h' : List.Forall₂ G.step c d) : List.Forall₂ G.step (a++c) (b++d) := by
  induction h with
  | nil => exact h'
  | cons hx _ ih => exact .cons hx ih

omit [Fintype V] in
lemma forward {G : Board V} {d : ℕ} {a b : List V}
    (h : List.Forall₂ (Reach G (d+1)) a b) :
    ∃ c, List.Forall₂ G.step a c ∧ List.Forall₂ (Reach G d) c b := by
  induction h with
  | nil => exact ⟨[],.nil,.nil⟩
  | cons hx _ ih =>
    rw [Reach] at hx
    obtain ⟨y,hy,hr⟩ := hx
    obtain ⟨c,hc,ht⟩ := ih
    exact ⟨y::c,.cons hy hc,.cons hr ht⟩

omit [Fintype V] in
lemma travelled {G : Board V} {a b : List V} (h : List.Forall₂ (Reach G 0) a b) :
    a = b := by
  induction h with
  | nil => rfl
  | cons hx _ ih => rw [Reach] at hx; rw [hx,ih]

omit [Fintype V] in
lemma fromHome {G : Board V} {d : ℕ} (h : ∀ x j, Reach G d x j) (o : V) (bs : List V) :
    List.Forall₂ (Reach G d) (List.replicate bs.length o) bs := by
  induction bs with
  | nil => exact .nil
  | cons _ _ ih => rw [List.length_cons,List.replicate_succ]; exact .cons (h _ _) ih

/-- Active cops protect the current bound while the remaining cops walk.
Only the prices of unreachable destinations may be discarded. -/
lemma travel {G : Board V} {m d : ℕ} {a b bs : List V} {q w : V → ℝ} {x : V}
    (h : List.Forall₂ (Reach G d) a b)
    (hq : Guard G (m+d) x bs q) (hw : ∀ j, 0 ≤ w j)
    (loss : Escape G (m+d) x (bs++a)) :
    ∃ (y : V) (cs : List V) (r v : V → ℝ),
      Guard G m y cs r ∧ Escape G m y (cs++b) ∧ (∀ j, 0 ≤ v j) ∧
      (∀ j, Reach G m y j → Reach G (m+d) x j ∧ v j = w j) ∧ dot v r ≤ dot w q := by
  classical
  induction d generalizing x bs q w a with
  | zero =>
    rw [travelled h] at loss
    exact ⟨x,bs,q,w,hq,loss,hw,fun _ h => ⟨h,rfl⟩,le_rfl⟩
  | succ d ih =>
    rw [← Nat.add_assoc, Escape] at loss
    rw [← Nat.add_assoc] at hq
    obtain ⟨z,hz,hl⟩ := loss
    obtain ⟨c,hc,hc'⟩ := forward h
    let u := fun j => if Reach G (m+d) z j then w j else 0
    have hu : ∀ j, 0 ≤ u j ∧ (u j ≠ 0 → Reach G (m+d) z j) := by
      intro j
      unfold u
      split
      · exact ⟨hw _,fun _ => by assumption⟩
      · simp
    obtain ⟨cs,f,hcs,hf,hcost⟩ := advance hq hz u hu
    obtain ⟨y,ts,r,v,hr,ht,hv,e,le⟩ :=
      ih hc' hf (fun j => (hu j).1) (hl _ (joinSteps hcs hc))
    refine ⟨y,ts,r,v,hr,ht,hv,?_,le.trans (hcost.trans ?_)⟩
    · intro j hj
      have hreach := (e j hj).1
      refine ⟨?_,(e j hj).2.trans (by simp [u,hreach])⟩
      rw [← Nat.add_assoc, Reach]
      exact ⟨z,hz,hreach⟩
    · apply sum_le_sum
      intro j _
      apply mul_le_mul_of_nonneg_right _ (hq.nonneg j)
      unfold u
      split
      · exact le_rfl
      · exact hw j
