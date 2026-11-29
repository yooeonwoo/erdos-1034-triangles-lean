module

/- The problem definition and theorem statements are copyright 2026 The Formal Conjectures
Authors and distributed under the Apache License, Version 2.0. -/

public import Erdos1034Triangles.Lower
public import Erdos1034Triangles.Upper
public import Erdos1034Triangles.K4Free

@[expose] public section

open Filter Finset SimpleGraph

namespace Erdos1034

def JoinedToTwo {V : Type*} (G : SimpleGraph V) (T Y : Finset V) : Prop :=
  ∀ y ∈ Y, ∃ u ∈ T, ∃ v ∈ T, u ≠ v ∧ G.Adj y u ∧ G.Adj y v

theorem erdos_1034.variants.lower_bound (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ (n : ℕ) in atTop, ∀ G : SimpleGraph (Fin n),
      (n : ℝ) ^ 2 / 4 < (G.edgeSet.ncard : ℝ) →
        ∃ T : Finset (Fin n), G.IsNClique 3 T ∧ ∃ Y : Finset (Fin n),
          JoinedToTwo G T Y ∧ (1 / 6 - ε) * (n : ℝ) ≤ (Y.card : ℝ) := by
  classical
  filter_upwards [eventually_ge_atTop 1] with n hn
  intro G he
  obtain ⟨i,j,hij,hc⟩ := Book.large_book G (by simp; omega) (by simpa using he)
  let Y := univ.filter (fun k => G.Adj i k ∧ G.Adj j k)
  rw [count_common, Fintype.card_fin] at hc
  change (n : ℝ)/6 < Y.card at hc
  have hp : 0 < Y.card := by exact_mod_cast (show (0:ℝ) < Y.card by linarith [show 0 ≤ (n : ℝ) by positivity])
  obtain ⟨k,hk⟩ := card_pos.mp hp
  have hk' := (mem_filter.mp hk).2
  refine ⟨{i,j,k}, is3Clique_triple_iff.mpr ⟨hij,hk'.1,hk'.2⟩,Y,?_,?_⟩
  · intro y hy
    obtain ⟨hi,hj⟩ := (mem_filter.mp hy).2
    exact ⟨i, by simp, j, by simp, hij.ne, hi.symm, hj.symm⟩
  · nlinarith [mul_nonneg hε.le (show 0 ≤ (n:ℝ) by positivity)]

theorem erdos_1034.variants.upper_bound (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ (n : ℕ) in atTop, ∃ G : SimpleGraph (Fin n),
      (n : ℝ) ^ 2 / 4 < (G.edgeSet.ncard : ℝ) ∧
        ∀ T : Finset (Fin n), G.IsNClique 3 T → ∀ Y : Finset (Fin n),
          JoinedToTwo G T Y → (Y.card : ℝ) ≤ (2 - Real.sqrt (5 / 2) + ε) * (n : ℝ) := by
  exact upperConstruction ε hε

theorem erdos_1034.variants.k4_free (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ (n : ℕ) in atTop, ∃ G : SimpleGraph (Fin n), G.CliqueFree 4 ∧
      (n : ℝ) ^ 2 / 4 < (G.edgeSet.ncard : ℝ) ∧
        ∀ T : Finset (Fin n), G.IsNClique 3 T → ∀ Y : Finset (Fin n),
          JoinedToTwo G T Y → (Y.card : ℝ) ≤ (2 * Real.sqrt 3 - 3 + ε) * (n : ℝ) := by
  exact k4FreeConstruction ε hε

theorem erdos_1034 :
    ¬ ∀ ε : ℝ, 0 < ε → ∀ᶠ (n : ℕ) in atTop, ∀ G : SimpleGraph (Fin n),
      (n : ℝ) ^ 2 / 4 < (G.edgeSet.ncard : ℝ) →
        ∃ T : Finset (Fin n), G.IsNClique 3 T ∧ ∃ Y : Finset (Fin n),
          JoinedToTwo G T Y ∧ (1 / 2 - ε) * (n : ℝ) < (Y.card : ℝ) := by
  intro h
  obtain ⟨n, ⟨G, he, hb⟩, hl⟩ := ((erdos_1034.variants.upper_bound (1/100) (by norm_num)).and
    (h (1/100) (by norm_num))).exists
  obtain ⟨T, hT, Y, hY, hy⟩ := hl G he
  have hs : (38 : ℝ) / 25 ≤ Real.sqrt (5 / 2) := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  nlinarith [hb T hT Y hY, mul_nonneg (sub_nonneg.mpr hs) (show 0 ≤ (n : ℝ) by positivity)]

end Erdos1034
