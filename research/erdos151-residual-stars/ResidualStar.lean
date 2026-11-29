import FormalConjectures.ErdosProblems.«151»
import Mathlib

/-! Coloring extensions and arithmetic for small Erdős 151 residuals. -/

open Finset SimpleGraph

namespace Erdos151Residual

variable {V : Type*}

def GoodColoring (G : SimpleGraph V) (U : Finset V) (color : V → V → Bool) : Prop :=
  ∀ ⦃x y z⦄, x ∈ U → y ∈ U → z ∈ U → G.Adj x y → G.Adj y z → G.Adj z x →
    ¬ (color x y = color y z ∧ color y z = color z x)

def ExtendibleAt (G : SimpleGraph V) (U : Finset V) (v : V) : Prop :=
  ∀ c : V → V → Bool, (∀ x y, c x y = c y x) →
    ∃ d : V → Bool, ∀ ⦃x y⦄, x ∈ U → y ∈ U →
      G.Adj v x → G.Adj v y → G.Adj x y → ¬ (d x = c x y ∧ d y = c x y)

section Star

variable [DecidableEq V]

theorem extend_coloring (G : SimpleGraph V) (U : Finset V) {v : V} (hv : v ∉ U)
    {c : V → V → Bool} (hc : ∀ x y, c x y = c y x) (hgood : GoodColoring G U c)
    (hlocal : ExtendibleAt G U v) :
    ∃ c' : V → V → Bool, (∀ x y, c' x y = c' y x) ∧
      GoodColoring G (insert v U) c' ∧ ∀ x ∈ U, ∀ y ∈ U, c' x y = c x y := by
  obtain ⟨d, hd⟩ := hlocal c hc
  let c' (x y : V) := if x = v then d y else if y = v then d x else c x y
  have hsym (x y) : c' x y = c' y x := by
    by_cases hx : x = v <;> by_cases hy : y = v <;> simp [c', hx, hy, hc x y]
  have hkeep (x) (hx : x ∈ U) (y) (hy : y ∈ U) : c' x y = c x y := by
    have hxv : x ≠ v := fun e => hv (e ▸ hx)
    have hyv : y ≠ v := fun e => hv (e ▸ hy)
    simp [c', hxv, hyv]
  have hvxy (x y) (hx : x ∈ U) (hy : y ∈ U)
      (hxv : G.Adj v x) (hyv : G.Adj v y) (hxy : G.Adj x y) :
      ¬ (c' v x = c' x y ∧ c' x y = c' y v) := by
    rintro ⟨h₁, h₂⟩
    rw [hkeep x hx y hy] at h₁ h₂
    rw [hsym y v] at h₂
    exact hd hx hy hxv hyv hxy ⟨by simpa [c'] using h₁, by simpa [c'] using h₂.symm⟩
  refine ⟨c', hsym, ?_, hkeep⟩
  intro x y z hx hy hz hxy hyz hzx he
  rcases mem_insert.mp hx with rfl | hxU
  · exact hvxy y z ((mem_insert.mp hy).resolve_left hxy.ne.symm)
      ((mem_insert.mp hz).resolve_left hzx.ne)
      hxy hzx.symm hyz he
  rcases mem_insert.mp hy with rfl | hyU
  · exact hvxy z x ((mem_insert.mp hz).resolve_left hyz.ne.symm) hxU hyz hxy.symm hzx
      ⟨he.2, he.2.symm.trans he.1.symm⟩
  rcases mem_insert.mp hz with rfl | hzU
  · exact hvxy x y hxU hyU hzx hyz.symm hxy ⟨he.2.symm.trans he.1.symm, he.1⟩
  rw [hkeep x hxU y hyU, hkeep y hyU z hzU, hkeep z hzU x hxU] at he
  exact hgood hxU hyU hzU hxy hyz hzx he

theorem extend_from_set (G : SimpleGraph V) (K W : Finset V) (hKW : K ⊆ W)
    (hlocal : ∀ v ∈ W, v ∉ K → ∀ U ⊆ W, ExtendibleAt G U v)
    {c : V → V → Bool} (hc : ∀ x y, c x y = c y x) (hgood : GoodColoring G K c) :
    ∃ c' : V → V → Bool, (∀ x y, c' x y = c' y x) ∧
      GoodColoring G W c' ∧ ∀ x ∈ K, ∀ y ∈ K, c' x y = c x y := by
  induction W using Finset.strongInductionOn
  rename_i W inductionHypothesis
  ·
    by_cases hEq : W = K
    · subst W
      exact ⟨c, hc, hgood, fun _ _ _ _ => rfl⟩
    have hProper : K ⊂ W := Finset.ssubset_iff_subset_ne.mpr ⟨hKW, Ne.symm hEq⟩
    obtain ⟨v, hvW, hvK⟩ := exists_of_ssubset hProper
    have hSmall : K ⊆ W.erase v := fun x hx =>
      mem_erase.mpr ⟨fun e => hvK (e ▸ hx), hKW hx⟩
    obtain ⟨c₁, hc₁, hgood₁, hkeep₁⟩ := inductionHypothesis (W.erase v)
      (erase_ssubset hvW) hSmall
      (fun x hx hn U hU => hlocal x (erase_subset v W hx) hn U (hU.trans (erase_subset v W)))
    obtain ⟨c₂, hc₂, hgood₂, hkeep₂⟩ := extend_coloring G (W.erase v) (notMem_erase v W)
      hc₁ hgood₁ (hlocal v hvW hvK _ (erase_subset v W))
    rw [insert_erase hvW] at hgood₂
    exact ⟨c₂, hc₂, hgood₂, fun x hx y hy =>
      (hkeep₂ x (hSmall hx) y (hSmall hy)).trans (hkeep₁ x hx y hy)⟩

theorem prescribe_star (G : SimpleGraph V) [DecidableRel G.Adj] (W : Finset V)
    {v : V} (hv : v ∈ W) (d : V → Bool)
    (hlink : ∀ ⦃x y z⦄, G.Adj v x → G.Adj v y → G.Adj v z →
      G.Adj x y → G.Adj y z → ¬ G.Adj z x)
    (hlocal : ∀ x ∈ W, x ≠ v → ¬ G.Adj v x → ∀ U ⊆ W, ExtendibleAt G U x) :
    ∃ c : V → V → Bool, (∀ x y, c x y = c y x) ∧ GoodColoring G W c ∧
      ∀ x ∈ W, G.Adj v x → c v x = d x := by
  let K := insert v (W.filter (G.Adj v))
  let seed (x y : V) := if x = v then d y else if y = v then d x else !(d x && d y)
  have hsym (x y) : seed x y = seed y x := by
    by_cases hx : x = v <;> by_cases hy : y = v <;> simp [seed, hx, hy, Bool.or_comm]
  have hKW : K ⊆ W := insert_subset hv (filter_subset _ _)
  have known (x : V) (hx : x ∈ K) (hne : x ≠ v) : G.Adj v x :=
    (mem_filter.mp ((mem_insert.mp hx).resolve_left hne)).2
  have star (x y : V) (hx : x ≠ v) (hy : y ≠ v) :
      ¬ (seed v x = seed x y ∧ seed x y = seed y v) := by
    cases h₁ : d x <;> cases h₂ : d y <;> simp [seed, hx, hy, h₁, h₂]
  have hgood : GoodColoring G K seed := by
    intro x y z hx hy hz hxy hyz hzx he
    by_cases hxv : x = v
    · subst x
      exact star y z hxy.ne.symm hzx.ne he
    by_cases hyv : y = v
    · subst y
      exact star z x hyz.ne.symm hxv ⟨he.2, he.2.symm.trans he.1.symm⟩
    by_cases hzv : z = v
    · subst z
      exact star x y hxv hyv ⟨he.2.symm.trans he.1.symm, he.1⟩
    exact hlink (known x hx hxv) (known y hy hyv) (known z hz hzv) hxy hyz hzx
  have extend (x : V) (hx : x ∈ W) (hn : x ∉ K) :
      ∀ U ⊆ W, ExtendibleAt G U x :=
    hlocal x hx (fun e => hn (mem_insert.mpr (Or.inl e)))
      (fun ha => hn (mem_insert_of_mem (mem_filter.mpr ⟨hx, ha⟩)))
  obtain ⟨c, hc, hcgood, hkeep⟩ := extend_from_set G K W hKW extend hsym hgood
  exact ⟨c, hc, hcgood, fun x hx hax =>
    (hkeep v (mem_insert_self v _) x (mem_insert_of_mem (mem_filter.mpr ⟨hx, hax⟩))).trans
      (by simp [seed])⟩

end Star

def Bare (G : SimpleGraph V) (x y : V) : Prop :=
  ¬ ∃ z, G.Adj z x ∧ G.Adj z y

def comparison (G : SimpleGraph V) (W : Finset V) (c : V → V → Bool)
    (hc : ∀ x y, c x y = c y x) : SimpleGraph V where
  Adj x y := x ∈ W ∧ y ∈ W ∧ G.Adj x y ∧ (c x y = true ∨ Bare G x y)
  symm := by
    constructor
    rintro x y ⟨hx, hy, hxy, h | h⟩
    · exact ⟨hy, hx, hxy.symm, Or.inl ((hc x y).symm.trans h)⟩
    · exact ⟨hy, hx, hxy.symm, Or.inr (fun ⟨z, hzy, hzx⟩ => h ⟨z, hzx, hzy⟩)⟩
  loopless := ⟨fun _ h => G.irrefl h.2.2.1⟩

theorem comparison_no_triangle (G : SimpleGraph V) (W : Finset V) (c : V → V → Bool)
    (hc : ∀ x y, c x y = c y x) (hgood : GoodColoring G W c)
    {x y z : V} (hxy : (comparison G W c hc).Adj x y) (hyz : (comparison G W c hc).Adj y z)
    (hzx : (comparison G W c hc).Adj z x) : False := by
  have red {a b d : V} (hab : (comparison G W c hc).Adj a b)
      (hda : G.Adj d a) (hdb : G.Adj d b) : c a b = true :=
    hab.2.2.2.resolve_right (fun h => h ⟨d, hda, hdb⟩)
  have h₁ := red hxy hzx.2.2.1 hyz.2.2.1.symm
  have h₂ := red hyz hxy.2.2.1 hzx.2.2.1.symm
  have h₃ := red hzx hyz.2.2.1 hxy.2.2.1.symm
  exact hgood hxy.1 hyz.1 hzx.1 hxy.2.2.1 hyz.2.2.1 hzx.2.2.1
    ⟨h₁.trans h₂.symm, h₂.trans h₃.symm⟩

theorem comparison_independent_avoids (G : SimpleGraph V) (W : Finset V) (c : V → V → Bool)
    (hc : ∀ x y, c x y = c y x) (hgood : GoodColoring G W c) {I : Set V}
    (hIW : I ⊆ W) (hI : (comparison G W c hc).IsIndepSet I) :
    (∀ ⦃x y⦄, x ∈ I → y ∈ I → G.Adj x y → ¬ Bare G x y) ∧
    (∀ ⦃x y z⦄, x ∈ I → y ∈ I → z ∈ I → G.Adj x y → G.Adj y z → ¬ G.Adj z x) := by
  have edges {x y : V} (hx : x ∈ I) (hy : y ∈ I) (hxy : G.Adj x y) :
      ¬ (c x y = true ∨ Bare G x y) :=
    fun h => hI hx hy hxy.ne ⟨hIW hx, hIW hy, hxy, h⟩
  refine ⟨fun x y hx hy hxy hb => edges hx hy hxy (Or.inr hb), ?_⟩
  intro x y z hx hy hz hxy hyz hzx
  have blue {a b : V} (ha : a ∈ I) (hb : b ∈ I) (hab : G.Adj a b) : c a b = false := by
    cases h : c a b
    · rfl
    · exact (edges ha hb hab (Or.inl h)).elim
  have h₁ := blue hx hy hxy
  have h₂ := blue hy hz hyz
  have h₃ := blue hz hx hzx
  exact hgood (hIW hx) (hIW hy) (hIW hz) hxy hyz hzx
    ⟨h₁.trans h₂.symm, h₂.trans h₃.symm⟩

theorem residual_link_budget (m t nonbareCut cost : ℕ) (hm : 9 ≤ m)
    (hPivot : 4 * (m - 9) ≤ 16 + cost)
    (hDegrees : cost + nonbareCut + 4 * t ≤ 112) :
    4 * m + nonbareCut + 4 * t ≤ 164 := by omega

theorem sparse_or_separated (m t nonbareCut : ℕ) (hm : 31 ≤ m)
    (h : 4 * m + nonbareCut + 4 * t ≤ 164) :
    t ≤ 9 ∨ (m = 31 ∧ t = 10 ∧ nonbareCut = 0) := by omega

end Erdos151Residual

#print axioms Erdos151Residual.extend_from_set
#print axioms Erdos151Residual.prescribe_star
#print axioms Erdos151Residual.comparison_no_triangle
#print axioms Erdos151Residual.comparison_independent_avoids
#print axioms Erdos151Residual.residual_link_budget
#print axioms Erdos151Residual.sparse_or_separated
