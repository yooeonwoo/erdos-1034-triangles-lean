module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Tactic

@[expose] public section

open Finset SimpleGraph

namespace Erdos1034

def SeesPair {V : Type*} (G : SimpleGraph V) (T : Finset V) (y : V) : Prop :=
  ∃ u ∈ T, ∃ v ∈ T, u ≠ v ∧ G.Adj y u ∧ G.Adj y v

def Bounded {V : Type*} (G : SimpleGraph V) (m : ℝ) : Prop :=
  ∀ T : Finset V, G.IsNClique 3 T → ∀ Y : Finset V, (∀ y ∈ Y, SeesPair G T y) → (Y.card : ℝ) ≤ m

theorem transfer {V : Type*} [Fintype V] {n : ℕ} (hn : Fintype.card V = n)
    (G : SimpleGraph V) {m : ℝ} (h : Bounded G m) :
    ∃ H : SimpleGraph (Fin n), H.edgeSet.ncard = G.edgeSet.ncard ∧ Bounded H m ∧
      (G.CliqueFree 4 → H.CliqueFree 4) := by
  classical
  let f := Fintype.equivFinOfCardEq hn
  refine ⟨G.map f.toEmbedding, ?_, ?_, ?_⟩
  · simpa only [edgeFinset, Set.toFinset_card, Set.fintypeCard_eq_ncard] using card_edgeFinset_map f.toEmbedding G
  · intro T hT Y hY
    obtain ⟨S, hS, rfl⟩ := (isNClique_map_iff (by decide)).mp hT
    have hb := h S hS (Y.map f.symm.toEmbedding) (by
      intro x hx
      obtain ⟨z, hz, rfl⟩ := mem_map.mp hx
      obtain ⟨u, hu, v, hv, huv, hzu, hzv⟩ := hY z hz
      obtain ⟨i, hi, rfl⟩ := mem_map.mp hu
      obtain ⟨j, hj, rfl⟩ := mem_map.mp hv
      refine ⟨i, hi, j, hj, fun e => huv (by rw [e]), ?_, ?_⟩
      · apply (SimpleGraph.map_adj_apply (f := f.toEmbedding)).mp
        simpa using hzu
      · apply (SimpleGraph.map_adj_apply (f := f.toEmbedding)).mp
        simpa using hzv)
    simpa using hb
  · intro h4 T hT
    obtain ⟨S, hS, _⟩ := (isNClique_map_iff (by decide)).mp hT
    exact h4 S hS

def cone {V : Type*} (B : Type*) (G : SimpleGraph V) : SimpleGraph (B ⊕ V) where
  Adj
    | .inl _, .inl _ => False
    | .inr x, .inr y => G.Adj x y
    | _, _ => True
  symm := ⟨by rintro (a|a) (b|b) h <;> first | exact G.adj_symm h | exact h⟩
  loopless := ⟨by rintro (a|a) <;> first | exact G.loopless.irrefl a | simp⟩

theorem degree_sum_if {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) : G.degree v = ∑ w, if G.Adj v w then 1 else 0 := by
  classical
  rw [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter, Finset.card_filter]

theorem cone_edges {V B : Type*} [Fintype V] [Fintype B] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : ℕ) (hd : ∀ v, G.degree v = d) :
    2 * (cone B G).edgeSet.ncard =
      2 * Fintype.card B * Fintype.card V + Fintype.card V * d := by
  classical
  let H := cone B G
  have hl (b : B) : H.degree (.inl b) = Fintype.card V := by
    rw [degree_sum_if, Fintype.sum_sum_type]
    simp [H, cone]
  have hr (v : V) : H.degree (.inr v) = Fintype.card B + d := by
    rw [degree_sum_if, Fintype.sum_sum_type, ← hd v, degree_sum_if]
    simp [H, cone]
  have h := H.sum_degrees_eq_twice_card_edges
  rw [Fintype.sum_sum_type] at h
  simp only [hl, hr, sum_const, card_univ, smul_eq_mul, edgeFinset, Set.toFinset_card, Set.fintypeCard_eq_ncard] at h
  dsimp [H] at h
  nlinarith

theorem cone_left {V B : Type*} {G : SimpleGraph V} {T : Finset (B ⊕ V)}
    (h : (cone B G).IsClique (T : Set _)) : T.toLeft.card ≤ 1 := by
  apply card_le_one.mpr
  intro a ha b hb
  by_contra hab
  exact h (mem_toLeft.mp ha) (mem_toLeft.mp hb) (fun e => hab (Sum.inl.inj e))

theorem cone_right {V B : Type*} {G : SimpleGraph V} {T : Finset (B ⊕ V)}
    (h : (cone B G).IsClique (T : Set _)) : G.IsClique (T.toRight : Set V) := by
  intro a ha b hb hab
  exact h (mem_toRight.mp ha) (mem_toRight.mp hb) (fun e => hab (Sum.inr.inj e))

theorem cone_neighbor {V B : Type*} {G : SimpleGraph V} {T Y : Finset (B ⊕ V)}
    (h : (cone B G).IsClique (T : Set _)) (hj : ∀ y ∈ Y, SeesPair (cone B G) T y)
    {x : V} (hx : x ∈ Y.toRight) : ∃ a ∈ T.toRight, G.Adj x a := by
  obtain ⟨u, hu, v, hv, huv, hxu, hxv⟩ := hj _ (mem_toRight.mp hx)
  cases u with
  | inr a => exact ⟨a, mem_toRight.mpr hu, hxu⟩
  | inl a =>
    cases v with
    | inr b => exact ⟨b, mem_toRight.mpr hv, hxv⟩
    | inl b => exact False.elim (h hu hv huv)

end Erdos1034
