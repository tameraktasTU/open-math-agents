import OMAReductions.R_Erdos151_erdos_151_variants_cliqueFree_four_R1_H1_R1_H1_R1_H2_R1_H3_R1
import Mathlib
open Finset SimpleGraph
open scoped Classical

namespace OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1

def H1 : Prop :=
  ∀ Q : SimpleGraph (Fin 20), Q.CliqueFree 3 →
    (¬ ∃ s, Q.IsNIndepSet 7 s) →
    ∀ X : Fin 7 → Finset (Fin 20),
      (∀ i, Q.IsIndepSet (X i : Set (Fin 20))) →
      (∀ i, 5 ≤ (X i).card ∧ (X i).card ≤ 6) →
      (∀ j, 6 ≤ (univ.filter (Q.Adj j)).card +
        (univ.filter (fun i : Fin 7 => j ∈ X i)).card ∧
        (univ.filter (Q.Adj j)).card +
        (univ.filter (fun i : Fin 7 => j ∈ X i)).card ≤ 7) →
      12 ≤ 1 + (univ.filter (fun i : Fin 7 => (X i).card = 6)).card +
        (univ.filter (fun j : Fin 20 => (univ.filter (Q.Adj j)).card +
          (univ.filter (fun i : Fin 7 => j ∈ X i)).card = 7)).card →
      Even (1 + (univ.filter (fun i : Fin 7 => (X i).card = 6)).card +
        (univ.filter (fun j : Fin 20 => (univ.filter (Q.Adj j)).card +
          (univ.filter (fun i : Fin 7 => j ∈ X i)).card = 7)).card) →
      (∑ i, (X i).card) ≤ 38 →
      ∃ T : Finset (Fin 20), Q.IsIndepSet (T : Set (Fin 20)) ∧
        (univ.filter (fun i : Fin 7 => ∃ j ∈ T, j ∈ X i)).card < T.card

def H2 : Prop :=
  ∀ Q : SimpleGraph (Fin 20), Q.CliqueFree 3 →
    (¬ ∃ s, Q.IsNIndepSet 7 s) →
    ∀ X : Fin 7 → Finset (Fin 20),
      (∀ i, Q.IsIndepSet (X i : Set (Fin 20))) →
      (∀ i, 5 ≤ (X i).card ∧ (X i).card ≤ 6) →
      (∀ j, 6 ≤ (univ.filter (Q.Adj j)).card +
        (univ.filter (fun i : Fin 7 => j ∈ X i)).card ∧
        (univ.filter (Q.Adj j)).card +
        (univ.filter (fun i : Fin 7 => j ∈ X i)).card ≤ 7) →
      12 ≤ 1 + (univ.filter (fun i : Fin 7 => (X i).card = 6)).card +
        (univ.filter (fun j : Fin 20 => (univ.filter (Q.Adj j)).card +
          (univ.filter (fun i : Fin 7 => j ∈ X i)).card = 7)).card →
      Even (1 + (univ.filter (fun i : Fin 7 => (X i).card = 6)).card +
        (univ.filter (fun j : Fin 20 => (univ.filter (Q.Adj j)).card +
          (univ.filter (fun i : Fin 7 => j ∈ X i)).card = 7)).card) →
      39 ≤ (∑ i, (X i).card) →
      ∃ T : Finset (Fin 20), Q.IsIndepSet (T : Set (Fin 20)) ∧
        (univ.filter (fun i : Fin 7 => ∃ j ∈ T, j ∈ X i)).card < T.card

private lemma filter_card_equiv {α β : Type} [Fintype α] [DecidableEq α]
    (s : Finset β) (e : α ≃ s) (p : β → Prop) [DecidablePred p] :
    (univ.filter (fun a => p (e a).val)).card = (s.filter p).card := by
  classical
  refine Finset.card_bij (fun j _ => (e j).val) ?_ ?_ ?_
  · intro j hj
    exact Finset.mem_filter.mpr ⟨(e j).property, (Finset.mem_filter.mp hj).2⟩
  · intro j₁ _ j₂ _ heq
    exact e.injective (Subtype.ext heq)
  · intro y hy
    obtain ⟨hyB, hadj⟩ := Finset.mem_filter.mp hy
    refine ⟨e.symm ⟨y, hyB⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · simpa using hadj
    · simp

private lemma hall_obstruction (G : SimpleGraph (Fin 28))
    (A T : Finset (Fin 28)) (hA : G.IsNIndepSet 7 A)
    (hT : G.IsIndepSet (T : Set (Fin 28))) (hdis : Disjoint A T)
    (hsmall : (A.filter (fun a => ∃ t ∈ T, G.Adj a t)).card < T.card) :
    ∃ s, G.IsNIndepSet 8 s := by
  classical
  let U := A.filter (fun a => ∃ t ∈ T, G.Adj a t)
  let W := A.filter (fun a => ¬ ∃ t ∈ T, G.Adj a t)
  have hUW : Disjoint U W := by
    rw [Finset.disjoint_left]
    intro x hx hy
    exact (Finset.mem_filter.mp hy).2 (Finset.mem_filter.mp hx).2
  have hcover : U ∪ W = A := by
    ext x
    simp only [U, W, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    · intro hx
      by_cases h : ∃ t ∈ T, G.Adj x t
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨hx, h⟩
  have hpart : U.card + W.card = A.card := by
    rw [← Finset.card_union_of_disjoint hUW, hcover]
  have hd : Disjoint T W := by
    rw [Finset.disjoint_left]
    intro x hx hy
    exact (Finset.disjoint_left.mp hdis) (Finset.mem_filter.mp hy).1 hx
  have hc : 8 ≤ (T ∪ W).card := by
    rw [Finset.card_union_of_disjoint hd]
    have h := hA.card_eq
    change U.card < T.card at hsmall
    omega
  obtain ⟨s, hs, hcard⟩ := Finset.exists_subset_card_eq hc
  refine ⟨s, ⟨?_, hcard⟩⟩
  intro x hx y hy hxy hadj
  have hx' := Finset.mem_union.mp (hs hx)
  have hy' := Finset.mem_union.mp (hs hy)
  rcases hx' with hxT | hxW <;> rcases hy' with hyT | hyW
  · exact hT hxT hyT hxy hadj
  · exact (Finset.mem_filter.mp hyW).2 ⟨x, hxT, hadj.symm⟩
  · exact (Finset.mem_filter.mp hxW).2 ⟨y, hyT, hadj⟩
  · exact hA.isIndepSet (Finset.mem_filter.mp hxW).1
      (Finset.mem_filter.mp hyW).1 hxy hadj

set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3 := by
  classical
  intro h1 h2 G hG hdeg hk heven
  by_contra hno
  have hpos : 0 < (univ.filter (fun v : Fin 28 => (univ.filter (G.Adj v)).card = 7)).card := by omega
  obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
  have hd := (Finset.mem_filter.mp hv).2
  let A := univ.filter (G.Adj v)
  let B := univ.filter (fun x : Fin 28 => x ≠ v ∧ ¬ G.Adj v x)
  have hA : G.IsNIndepSet 7 A := by
    refine ⟨?_, hd⟩
    intro x hx y hy hxy
    exact G.isIndepSet_neighborSet_of_triangleFree hG v
      (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2 hxy
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hx hy
    exact (Finset.mem_filter.mp hy).2.2 (Finset.mem_filter.mp hx).2
  have hvA : v ∉ A := fun h => G.irrefl (Finset.mem_filter.mp h).2
  have hvB : v ∉ B := fun h => (Finset.mem_filter.mp h).2.1 rfl
  have huniv : insert v (A ∪ B) = univ := by
    ext x
    simp only [A, B, Finset.mem_insert, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and, iff_true]
    by_cases hx : x = v
    · exact Or.inl hx
    · by_cases h : G.Adj v x
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨hx, h⟩)
  have hc : B.card = 20 := by
    have h := congrArg Finset.card huniv
    rw [Finset.card_insert_of_notMem (by simp [hvA, hvB]),
      Finset.card_union_of_disjoint hAB, hA.card_eq] at h
    simp at h
    omega
  let a : Fin 7 ≃ A := (Fintype.equivFinOfCardEq (by simpa [Fintype.card_coe] using hA.card_eq)).symm
  let b : Fin 20 ≃ B := (Fintype.equivFinOfCardEq (by simpa [Fintype.card_coe] using hc)).symm
  let f : Fin 20 → Fin 28 := fun j => (b j).val
  have hf : Function.Injective f := fun i j h => b.injective (Subtype.ext h)
  let Q : SimpleGraph (Fin 20) := {
    Adj := fun i j => G.Adj (f i) (f j)
    symm := ⟨fun _ _ h => h.symm⟩
    loopless := ⟨fun _ h => G.irrefl h⟩
  }
  let X : Fin 7 → Finset (Fin 20) := fun i => univ.filter (fun j => G.Adj (a i).val (f j))
  have hQ : Q.CliqueFree 3 := by
    intro s hs
    apply hG (s.image f)
    refine ⟨?_, ?_⟩
    · intro x hx y hy hxy
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
      exact hs.isClique hi hj (fun e => hxy (congrArg f e))
    · rw [Finset.card_image_of_injective s hf, hs.card_eq]
  have hmap (T : Finset (Fin 20)) (hT : Q.IsIndepSet (T : Set (Fin 20))) :
      G.IsIndepSet (T.image f : Set (Fin 28)) := by
    intro x hx y hy hxy hadj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
    exact hT hi hj (fun e => hxy (congrArg f e)) hadj
  have hnon (T : Finset (Fin 20)) (x : Fin 28) (hx : x ∈ T.image f) :
      x ≠ v ∧ ¬ G.Adj v x := by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
    exact (Finset.mem_filter.mp (b j).property).2
  have hQno : ¬ ∃ s, Q.IsNIndepSet 7 s := by
    rintro ⟨T, hT⟩
    apply hno
    have hvT : v ∉ T.image f := fun h => (hnon T v h).1 rfl
    refine ⟨insert v (T.image f), ⟨?_, ?_⟩⟩
    · intro x hx y hy hxy hadj
      simp only [Finset.mem_coe, Finset.mem_insert] at hx hy
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · exact hxy rfl
      · exact (hnon T y hy).2 hadj
      · exact (hnon T x hx).2 hadj.symm
      · exact hmap T hT.isIndepSet hx hy hxy hadj
    · rw [Finset.card_insert_of_notMem hvT, Finset.card_image_of_injective T hf, hT.card_eq]
  have hX (i : Fin 7) : Q.IsIndepSet (X i : Set (Fin 20)) := by
    intro x hx y hy hxy
    exact G.isIndepSet_neighborSet_of_triangleFree hG (a i).val
      (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2 (hf.ne hxy)
  have hcol (i : Fin 7) : (univ.filter (G.Adj (a i).val)).card = 1 + (X i).card := by
    have hae := (Finset.mem_filter.mp (a i).property).2
    have heq : univ.filter (G.Adj (a i).val) = insert v (B.filter (G.Adj (a i).val)) := by
      ext y
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro hy
        by_cases hyv : y = v
        · exact Or.inl hyv
        · refine Or.inr ⟨⟨hyv, ?_⟩, hy⟩
          intro hvy
          exact hA.isIndepSet (a i).property (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvy⟩) hy.ne hy
      · rintro (rfl | ⟨_, hy⟩)
        · exact hae.symm
        · exact hy
    rw [heq, Finset.card_insert_of_notMem (fun h => hvB (Finset.mem_filter.mp h).1)]
    have he := filter_card_equiv B b (G.Adj (a i).val)
    change (X i).card = (B.filter (G.Adj (a i).val)).card at he
    omega
  have hcols (i : Fin 7) : 5 ≤ (X i).card ∧ (X i).card ≤ 6 := by
    have h := hdeg (a i).val
    have he := hcol i
    omega
  have hrow (j : Fin 20) : (univ.filter (G.Adj (f j))).card =
      (univ.filter (Q.Adj j)).card + (univ.filter (fun i : Fin 7 => j ∈ X i)).card := by
    have hvj := (Finset.mem_filter.mp (b j).property).2
    have heq : univ.filter (G.Adj (f j)) =
        (B.filter (G.Adj (f j))) ∪ (A.filter (G.Adj (f j))) := by
      ext y
      simp only [B, A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      constructor
      · intro hy
        have hyv : y ≠ v := fun e => hvj.2 (e ▸ hy).symm
        by_cases h : G.Adj v y
        · exact Or.inr ⟨h, hy⟩
        · exact Or.inl ⟨⟨hyv, h⟩, hy⟩
      · rintro (⟨_, hy⟩ | ⟨_, hy⟩) <;> exact hy
    have hdis : Disjoint (B.filter (G.Adj (f j))) (A.filter (G.Adj (f j))) := by
      rw [Finset.disjoint_left]
      intro y hy hy'
      exact (Finset.disjoint_left.mp hAB) (Finset.mem_filter.mp hy').1 (Finset.mem_filter.mp hy).1
    rw [heq, Finset.card_union_of_disjoint hdis]
    have hb := filter_card_equiv B b (G.Adj (f j))
    change (univ.filter (Q.Adj j)).card = (B.filter (G.Adj (f j))).card at hb
    have ha := filter_card_equiv A a (G.Adj (f j))
    have hfilt : univ.filter (fun i : Fin 7 => j ∈ X i) =
        univ.filter (fun i : Fin 7 => G.Adj (f j) (a i).val) := by
      ext i
      simp only [X, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.symm, fun h => h.symm⟩
    rw [hfilt, ha, hb]
  have hrows (j : Fin 20) : 6 ≤ (univ.filter (Q.Adj j)).card +
        (univ.filter (fun i : Fin 7 => j ∈ X i)).card ∧
        (univ.filter (Q.Adj j)).card +
        (univ.filter (fun i : Fin 7 => j ∈ X i)).card ≤ 7 := by
    rw [← hrow j]
    exact hdeg (f j)
  let K := univ.filter (fun x : Fin 28 => (univ.filter (G.Adj x)).card = 7)
  have hK : K = insert v ((A.filter (fun x => (univ.filter (G.Adj x)).card = 7)) ∪
      (B.filter (fun x => (univ.filter (G.Adj x)).card = 7))) := by
    ext x
    simp only [K, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_union]
    constructor
    · intro hx
      by_cases e : x = v
      · exact Or.inl e
      · by_cases h : G.Adj v x
        · exact Or.inr (Or.inl ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, hx⟩)
        · exact Or.inr (Or.inr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, h⟩, hx⟩)
    · rintro (rfl | ⟨_, hx⟩ | ⟨_, hx⟩)
      · exact hd
      · exact hx
      · exact hx
  have hKdis : Disjoint (A.filter (fun x => (univ.filter (G.Adj x)).card = 7))
      (B.filter (fun x => (univ.filter (G.Adj x)).card = 7)) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    exact (Finset.disjoint_left.mp hAB) (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1
  have hKv : v ∉ (A.filter (fun x => (univ.filter (G.Adj x)).card = 7)) ∪
      (B.filter (fun x => (univ.filter (G.Adj x)).card = 7)) := by
    simp [hvA, hvB]
  have hKa := filter_card_equiv A a (fun x => (univ.filter (G.Adj x)).card = 7)
  have hKb := filter_card_equiv B b (fun x => (univ.filter (G.Adj x)).card = 7)
  have hFa : univ.filter (fun i : Fin 7 => (univ.filter (G.Adj (a i).val)).card = 7) =
      univ.filter (fun i : Fin 7 => (X i).card = 6) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hcol i]
    omega
  have hFb : univ.filter (fun j : Fin 20 => (univ.filter (G.Adj (b j).val)).card = 7) =
      univ.filter (fun j : Fin 20 => (univ.filter (Q.Adj j)).card +
        (univ.filter (fun i : Fin 7 => j ∈ X i)).card = 7) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact congrArg (fun n : ℕ => n = 7) (hrow j) |>.to_iff
  have hKcard : K.card = 1 + (univ.filter (fun i : Fin 7 => (X i).card = 6)).card +
      (univ.filter (fun j : Fin 20 => (univ.filter (Q.Adj j)).card +
        (univ.filter (fun i : Fin 7 => j ∈ X i)).card = 7)).card := by
    rw [hK, Finset.card_insert_of_notMem hKv, Finset.card_union_of_disjoint hKdis, ← hKa, ← hKb, hFa, hFb]
    omega
  change 12 ≤ K.card at hk
  change Even K.card at heven
  rw [hKcard] at hk heven
  have hex : ∃ T : Finset (Fin 20), Q.IsIndepSet (T : Set (Fin 20)) ∧
      (univ.filter (fun i : Fin 7 => ∃ j ∈ T, j ∈ X i)).card < T.card := by
    by_cases h : (∑ i, (X i).card) ≤ 38
    · exact h1 Q hQ hQno X hX hcols hrows hk heven h
    · exact h2 Q hQ hQno X hX hcols hrows hk heven (by omega)
  obtain ⟨T, hT, hsmall⟩ := hex
  let S := T.image f
  have hdis : Disjoint A S := by
    rw [Finset.disjoint_left]
    intro x hx hs
    exact (hnon T x hs).2 (Finset.mem_filter.mp hx).2
  have htouch := filter_card_equiv A a (fun x => ∃ t ∈ S, G.Adj x t)
  have hfilters : univ.filter (fun i : Fin 7 => ∃ j ∈ T, j ∈ X i) =
      univ.filter (fun i : Fin 7 => ∃ t ∈ S, G.Adj (a i).val t) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, hj, hx⟩
      exact ⟨f j, Finset.mem_image.mpr ⟨j, hj, rfl⟩, (Finset.mem_filter.mp hx).2⟩
    · rintro ⟨t, ht, hx⟩
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ht
      exact ⟨j, hj, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
  rw [hfilters, htouch, ← Finset.card_image_of_injective T hf] at hsmall
  exact hno (hall_obstruction G A S hA (hmap T hT) hdis hsmall)

end OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1

