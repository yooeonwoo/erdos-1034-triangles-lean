module

public import Erdos1034Triangles.Bipartite

@[expose] public section

open Filter Finset SimpleGraph

namespace Erdos1034

theorem k4FreeConstruction (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ (n : ℕ) in atTop, ∃ G : SimpleGraph (Fin n), G.CliqueFree 4 ∧
      (n : ℝ) ^ 2 / 4 < (G.edgeSet.ncard : ℝ) ∧
        Bounded G ((2 * Real.sqrt 3 - 3 + ε) * (n : ℝ)) := by
  classical
  -- The fractions a and k solve a*k = (2*a - 1/2)^2 at the optimal part size.
  let a := Real.sqrt 3 / 6
  let k := 7 * a - 2
  have ha2 : a ^ 2 = 1 / 12 := by
    dsimp [a]; nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
  have ha0 : 0 ≤ a := by dsimp [a]; positivity
  have ha : 2 / 7 < a := by nlinarith
  have ha' : a < 3 / 10 := by nlinarith
  have hk : 0 < k := by dsimp [k]; linarith
  have hk' : k < 1 / 10 := by dsimp [k]; linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (24 / ε)
  filter_upwards [eventually_ge_atTop (max 1000 N)] with n hn
  have hn1 : (1000 : ℝ) ≤ n := by exact_mod_cast (le_trans (le_max_left ..) hn : 1000 ≤ n)
  have hεn : 24 < ε * n := by
    have hNn : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_trans (le_max_right ..) hn : N ≤ n)
    have hh := (div_lt_iff₀ hε).mp (hN.trans_le hNn)
    linarith
  let t := ⌊a * n⌋₊
  -- The additive slack absorbs both floor errors and makes the edge inequality strict.
  let d := ⌊k * n⌋₊ + 11
  let b := n - 2*t
  have htU : (t : ℝ) ≤ a*n := Nat.floor_le (by positivity)
  have htL : a*n < (t : ℝ) + 1 := Nat.lt_floor_add_one _
  have hdU : (d : ℝ) ≤ k*n + 11 := by
    dsimp [d]; push_cast; linarith [Nat.floor_le (show 0 ≤ k*n by positivity)]
  have hdL : k*n + 10 < (d : ℝ) := by
    dsimp [d]; push_cast; linarith [Nat.lt_floor_add_one (k*n)]
  have han : (2/7 : ℝ)*n ≤ a*n := by gcongr
  have han' : a*n ≤ (3/10 : ℝ)*n := by gcongr
  have hkn : k*n ≤ (1/10 : ℝ)*n := by gcongr
  have htpos : 0 < t := by exact_mod_cast (show (0:ℝ) < t by linarith)
  let : NeZero t := ⟨htpos.ne'⟩
  have hdt : d < t := by exact_mod_cast (show (d:ℝ) < t by linarith)
  have htn : 2*t ≤ n := by exact_mod_cast (show 2*(t:ℝ) ≤ n by linarith)
  have hbR : (b:ℝ) = n - 2*(t:ℝ) := by simp [b, Nat.cast_sub htn]
  let H := cone (Fin b) (cyclicBip t d)
  obtain ⟨G, hG, hY, h4⟩ := transfer (V := Fin b ⊕ (Fin t ⊕ Fin t)) (n := n)
    (by simp [b]; omega) H (cyclic_bound b t d hdt)
  refine ⟨G, h4 (cyclic_no_four b t d), ?_, ?_⟩
  · have he := cone_edges (B := Fin b) (cyclicBip t d) d (cyclic_degree hdt)
    simp only [Fintype.card_sum, Fintype.card_fin] at he
    change 2 * H.edgeSet.ncard = _ at he
    have heR := congrArg (Nat.cast : ℕ → ℝ) he
    push_cast at heR
    rw [hbR] at heR
    have heq : (2*(a*n) - n/2)^2 = (a*n)*(k*n) := by
      dsimp [k]
      linear_combination -3 * (n:ℝ)^2 * ha2
    have hs : (2*(t:ℝ) - n/2)^2 ≤ (2*(a*n) - n/2)^2 := by
      apply sq_le_sq' <;> linarith
    have hprod : (a*n-1)*(k*n+10) ≤ (t:ℝ)*d := by
      apply mul_le_mul (show a*n-1 ≤ (t:ℝ) by linarith) hdL.le (by positivity) (by positivity)
    have hgap : (a*n)*(k*n) < (a*n-1)*(k*n+10) := by nlinarith only [han, hkn, hn1]
    rw [hG]
    nlinarith only [heR, heq, hs, hprod, hgap]
  · intro T hT Y hj
    have hy := hY T hT Y hj
    push_cast at hy
    rw [hbR] at hy
    dsimp [k, a] at hdU htL
    nlinarith only [hy, hdU, htL, hεn]

end Erdos1034
