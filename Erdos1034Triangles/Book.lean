module

public import Erdos1034Triangles.Moments

@[expose] public section

open SimpleGraph Finset
open scoped Classical

namespace Erdos1034.Book

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- Sum the three-neighborhood inclusion-exclusion inequality over ordered triangles. -/
private theorem triangle_estimate :
    3 * E G (fun i j => C G i j * (D G i + D G j)) ≤
      2 * (Fintype.card V : ℝ) * E G (C G) + 6 * E G (fun i j => C G i j * C G i j) := by
  let v1 := P G (fun i _ _ => D G i)
  let e2 := E G (fun i j => C G i j * C G i j)
  have vj : P G (fun _ j _ => D G j) = v1 := P_rot G (fun i _ _ => D G i)
  have vk : P G (fun _ _ k => D G k) = v1 := (P_rot G (fun _ j _ => D G j)).trans vj
  have cij : P G (fun i j _ => C G i j) = e2 := P_edge G (C G)
  have cjk : P G (fun _ j k => C G j k) = e2 := (P_rot G (fun i j _ => C G i j)).trans cij
  have cki : P G (fun i _ k => C G k i) = e2 := (P_rot G (fun _ j k => C G j k)).trans cjk
  have cn : P G (fun _ _ _ => (Fintype.card V : ℝ)) = Fintype.card V * E G (C G) := by
    rw [P_edge G (fun _ _ => (Fintype.card V : ℝ))]
    simpa only [mul_comm (C G _ _)] using E_scale G (Fintype.card V) (C G)
  have h := P_mono G (triple_cover G)
  simp only [P_add, vj, vk, cij, cjk, cki, cn] at h
  have h2 := P_edge G (fun i j => D G i + D G j)
  rw [P_add, vj] at h2
  change v1 + v1 = _ at h2
  change v1 + v1 + v1 ≤ _ at h
  dsimp [e2] at h
  linarith

private theorem endpoint_sum :
    E G (fun i j => D G i + D G j) = 2 * ∑ i, (D G i)^2 := by
  have h : E G (fun i _ => D G i) = ∑ i, (D G i)^2 := by
    unfold E
    apply sum_congr rfl
    intro i _
    simp only [← sum_mul]
    change D G i * D G i = _
    ring
  rw [E_add, E_swap G (fun i _ => D G i), h]
  ring

/-- Above the Mantel threshold an edge has more than one sixth of the vertices
as common neighbors. Here E sums over ordered edges. -/
theorem large_book (hn : 0 < Fintype.card V)
    (he : (Fintype.card V : ℝ)^2 / 4 < G.edgeSet.ncard) :
    ∃ i j, G.Adj i j ∧ (Fintype.card V : ℝ) / 6 < C G i j := by
  classical
  let n : ℝ := Fintype.card V
  let b := n / 6
  let u := E G (fun _ _ => 1)
  let z := E G (C G)
  let w := E G (fun i j => C G i j * (D G i + D G j))
  let x := E G (fun i j => C G i j * C G i j)
  let s := E G (fun i j => D G i + D G j)
  have hn' : 0 < n := by dsimp [n]; exact_mod_cast hn
  have hu : n^2 / 2 < u := by
    have := edge_total G
    dsimp [n,u]; linarith
  have hb : 0 < b := by dsimp [b]; positivity
  have hd : u = ∑ i, D G i := by simp [u, E, D]
  have hc : u^2 ≤ n * ∑ i, (D G i)^2 := by
    rw [hd]
    simpa [n] using (sq_sum_le_card_mul_sum_sq (s := (univ : Finset V)) (f := D G))
  -- Cauchy–Schwarz forces a positive excess in the endpoint degree sum.
  have hpos : 0 < s - n*u := by
    have hu0 : 0 < u := (show 0 ≤ n^2/2 by positivity).trans_lt hu
    have h1 := mul_lt_mul_of_pos_right hu hu0
    rw [show s = 2 * ∑ i, (D G i)^2 from endpoint_sum G]
    apply pos_of_mul_pos_right (a := n) _ hn'.le
    nlinarith only [hc,h1]
  by_contra! hsmall
  have hsmall' (i j : V) (h : G.Adj i j) : C G i j ≤ b := hsmall i j h
  have hx : x ≤ b * z := by
    rw [← E_scale]
    exact E_mono G (fun i j hij => mul_le_mul_of_nonneg_right (hsmall' i j hij)
      (by unfold C A; positivity))
  -- Multiply the two nonnegative gaps from the assumed book bound and the union bound.
  have hineq := E_mono G (f := fun i j =>
      n * C G i j + b * ((D G i + D G j) - n * 1) - b * C G i j + C G i j * C G i j)
      (g := fun i j => C G i j * (D G i + D G j)) (by
    intro i j hij
    have h1 : 0 ≤ b - C G i j := sub_nonneg.mpr (hsmall' i j hij)
    have h2 : 0 ≤ n + C G i j - (D G i + D G j) := sub_nonneg.mpr (pair_cover G i j)
    nlinarith only [mul_nonneg h1 h2])
  simp only [E_add, E_sub, E_scale] at hineq
  rw [← E_add G (fun i _ => D G i) (fun _ j => D G j)] at hineq
  change n*z + b*(s-n*u) - b*z + x ≤ w at hineq
  have htri : 3*w ≤ 2*n*z + 6*x := triangle_estimate G
  have hzero : 6*b = n := by dsimp [b]; ring
  nlinarith only [hineq, htri, hx, mul_pos hb hpos, congrArg (fun r : ℝ => r*z) hzero]

end Erdos1034.Book
