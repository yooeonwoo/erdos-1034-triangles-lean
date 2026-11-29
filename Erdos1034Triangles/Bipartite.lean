module

public import Erdos1034Triangles.Counting
public import Mathlib.Order.Interval.Finset.Fin

@[expose] public section

open Finset SimpleGraph
open scoped Classical

namespace Erdos1034

/-- On two cyclic parts, join x to y when their sum lies in the first d residues. -/
def cyclicBip (t d : ℕ) [NeZero t] : SimpleGraph (Fin t ⊕ Fin t) where
  Adj
    | .inl a, .inr b => (a + b).val < d
    | .inr b, .inl a => (a + b).val < d
    | _, _ => False
  symm := ⟨by rintro (a|a) (b|b) h <;> exact h⟩
  loopless := ⟨by rintro (x|x) <;> exact id⟩

private theorem translate_count {t d : ℕ} [NeZero t] (hd : d < t) (a : Fin t) :
    (∑ b : Fin t, if (a + b).val < d then 1 else 0) = d := by
  let f (b : Fin t) : ℕ := if b.val < d then 1 else 0
  change (∑ b, f (a + b)) = d
  rw [show (∑ b, f (a+b)) = ∑ b, f b from Equiv.sum_comp (Equiv.addLeft a) f]
  change (∑ b : Fin t, if b < (⟨d, hd⟩ : Fin t) then 1 else 0) = d
  rw [← card_filter]
  convert Fin.card_Iio (⟨d, hd⟩ : Fin t) using 2
  ext x
  simp

theorem cyclic_degree {t d : ℕ} [NeZero t] (hd : d < t) (v : Fin t ⊕ Fin t) :
    (cyclicBip t d).degree v = d := by
  classical
  rw [degree_sum_if, Fintype.sum_sum_type]
  cases v with
  | inl a =>
    simp [cyclicBip]
    convert! translate_count hd a using 1
    apply sum_congr rfl
    intro x _
    split_ifs with hx
    · exact ite_eq_left hx
    · exact ite_eq_right hx
  | inr a =>
    have h : (∑ x : Fin t, if (x + a).val < d then 1 else 0) = d := by
      simpa only [add_comm a] using translate_count hd a
    simp [cyclicBip]
    convert! h using 1
    apply sum_congr rfl
    intro x _
    split_ifs with hx
    · exact ite_eq_left hx
    · exact ite_eq_right hx

private theorem bip_clique_size {t d : ℕ} [NeZero t] {S : Finset (Fin t ⊕ Fin t)}
    (hc : (cyclicBip t d).IsClique (S : Set _)) : S.card ≤ 2 := by
  have hL : S.toLeft.card ≤ 1 := card_le_one.mpr (by
    intro a ha b hb
    by_contra hn
    exact hc (mem_toLeft.mp ha) (mem_toLeft.mp hb) (fun e => hn (Sum.inl.inj e)))
  have hR : S.toRight.card ≤ 1 := card_le_one.mpr (by
    intro a ha b hb
    by_contra hn
    exact hc (mem_toRight.mp ha) (mem_toRight.mp hb) (fun e => hn (Sum.inr.inj e)))
  have := @card_toLeft_add_card_toRight _ _ S
  omega

theorem cyclic_no_four (b t d : ℕ) [NeZero t] :
    (cone (Fin b) (cyclicBip t d)).CliqueFree 4 := by
  intro T hT
  have hl := cone_left hT.1
  have hr := bip_clique_size (cone_right hT.1)
  have hc := @card_toLeft_add_card_toRight _ _ T
  have := hT.2
  omega

theorem cyclic_bound (b t d : ℕ) [NeZero t] (hd : d < t) :
    Bounded (cone (Fin b) (cyclicBip t d)) (b + 2*d : ℕ) := by
  classical
  intro T hT Y hj
  have hl := cone_left hT.1
  have hr := bip_clique_size (cone_right hT.1)
  have hc := @card_toLeft_add_card_toRight _ _ T
  have := hT.2
  obtain ⟨a, c, _, hac⟩ := card_eq_two.mp (show T.toRight.card = 2 by omega)
  let G := cyclicBip t d
  have hs : Y.toRight ⊆ G.neighborFinset a ∪ G.neighborFinset c := by
    intro x hx
    obtain ⟨z, hz, hzx⟩ := cone_neighbor hT.1 hj hx
    rw [hac] at hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact mem_union_left _ ((G.mem_neighborFinset _ _).mpr hzx.symm)
    · exact mem_union_right _ ((G.mem_neighborFinset _ _).mpr hzx.symm)
  have h1 := (card_le_card hs).trans (card_union_le _ _)
  simp only [card_neighborFinset_eq_degree, G, cyclic_degree hd] at h1
  have h2 := card_le_univ Y.toLeft
  simp only [Fintype.card_fin] at h2
  have h3 := @card_toLeft_add_card_toRight _ _ Y
  exact_mod_cast (show Y.card ≤ b + 2*d by omega)

end Erdos1034
