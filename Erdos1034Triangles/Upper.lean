module

public import Erdos1034Triangles.Counting

@[expose] public section

open Filter Finset SimpleGraph

namespace Erdos1034

/-- Six disjoint cliques, each of order t. -/
private def blocks (t : ℕ) : SimpleGraph (Fin 6 × Fin t) where
  Adj x y := x.1 = y.1 ∧ x.2 ≠ y.2
  symm := ⟨fun _ _ h => ⟨h.1.symm, Ne.symm h.2⟩⟩
  loopless := ⟨fun _ h => h.2 rfl⟩

open scoped Classical in
private theorem blocks_deg (t : ℕ) (v : Fin 6 × Fin t) :
    (blocks t).degree v = t - 1 := by
  classical
  have hn : (blocks t).neighborFinset v = {v.1} ×ˢ (univ.erase v.2) := by
    ext y
    rw [mem_neighborFinset, mem_product]
    change (v.1 = y.1 ∧ v.2 ≠ y.2) ↔ _
    simp only [mem_singleton, mem_erase, mem_univ, and_true]
    tauto
  rw [← card_neighborFinset_eq_degree, hn]
  simp

private theorem blocks_bound (b t : ℕ) :
    Bounded (cone (Fin b) (blocks t)) (b + t : ℕ) := by
  classical
  intro T hT Y hj
  have hL := cone_left hT.1
  have hR := cone_right hT.1
  have hcard := @card_toLeft_add_card_toRight _ _ T
  have hthree := hT.2
  obtain ⟨p, hp⟩ := card_pos.mp (show 0 < T.toRight.card by omega)
  have sub : Y.toRight ⊆ {p.1} ×ˢ (univ : Finset (Fin t)) := by
    intro x hx
    obtain ⟨a, ha, hxa⟩ := cone_neighbor hT.1 hj hx
    have heq : a.1 = p.1 := by
      by_cases e : a = p
      · rw [e]
      · exact (hR ha hp e).1
    exact mem_product.mpr ⟨mem_singleton.mpr (hxa.1.trans heq), mem_univ _⟩
  have h1 := card_le_card sub
  have h2 := card_le_univ Y.toLeft
  have h3 := @card_toLeft_add_card_toRight _ _ Y
  simp at h1 h2
  exact_mod_cast (show Y.card ≤ b + t by omega)

theorem upperConstruction (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ (n : ℕ) in atTop, ∃ G : SimpleGraph (Fin n),
      (n : ℝ) ^ 2 / 4 < (G.edgeSet.ncard : ℝ) ∧
        Bounded G ((2 - Real.sqrt (5 / 2) + ε) * (n : ℝ)) := by
  classical
  filter_upwards [eventually_ge_atTop 60000] with n hn
  -- Put seven vertices per block and eighteen on the independent side per batch of sixty.
  let q := n / 60
  let r := n % 60
  let t := 7 * q
  let b := 18 * q + r
  have hn' : n = 60 * q + r := by dsimp [q, r]; omega
  have hq : 1000 ≤ q := by dsimp [q]; omega
  have hr : r < 60 := Nat.mod_lt _ (by decide)
  have ht : 1 ≤ t := by dsimp [t]; omega
  let H := cone (Fin b) (blocks t)
  obtain ⟨G, hG, hb, _⟩ := transfer (V := Fin b ⊕ (Fin 6 × Fin t))
    (n := n) (by simp [b, t]; omega) H (blocks_bound b t)
  have hedge := cone_edges (B := Fin b) (blocks t) (t - 1) (blocks_deg t)
  simp only [Fintype.card_fin, Fintype.card_prod] at hedge
  change 2 * H.edgeSet.ncard = _ at hedge
  have hnR : (n : ℝ) = 60 * (q : ℝ) + r := by exact_mod_cast hn'
  have hE : 2 * (H.edgeSet.ncard : ℝ) =
      2 * (18 * (q : ℝ) + r) * (6 * (7 * q)) + (6 * (7 * q)) * (7 * q - 1) := by
    have h := congrArg (Nat.cast : ℕ → ℝ) hedge
    push_cast [Nat.cast_sub ht, b, t] at h
    exact h
  refine ⟨G, ?_, ?_⟩
  · rw [hG, hnR]
    have hq' : (1000 : ℝ) ≤ q := by exact_mod_cast hq
    have hr' : (r : ℝ) < 60 := by exact_mod_cast hr
    nlinarith [mul_nonneg (show 0 ≤ (q : ℝ) - 1000 by linarith)
      (show 0 ≤ (q : ℝ) by positivity), mul_nonneg (show 0 ≤ (r : ℝ) by positivity)
      (show 0 ≤ (60 : ℝ) - r by linarith), mul_nonneg (show 0 ≤ (q : ℝ) by positivity)
      (show 0 ≤ (r : ℝ) by positivity)]
  · intro T hT Y hY
    have hy := hb T hT Y hY
    have hs : Real.sqrt (5 / 2) ≤ (791 : ℝ) / 500 := by
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    have hh : b + t ≤ (209 * n) / 500 := by dsimp [b, t]; omega
    have hh' : 500 * (b + t : ℕ) ≤ 209 * n := by omega
    have hhR : 500 * ((b + t : ℕ) : ℝ) ≤ 209 * (n : ℝ) := by exact_mod_cast hh'
    nlinarith [mul_nonneg (show 0 ≤ (791 : ℝ) / 500 - Real.sqrt (5 / 2) by linarith)
      (show 0 ≤ (n : ℝ) by positivity), mul_nonneg hε.le (show 0 ≤ (n : ℝ) by positivity)]

end Erdos1034
