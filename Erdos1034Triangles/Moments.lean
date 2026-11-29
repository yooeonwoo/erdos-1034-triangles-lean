module

public import Erdos1034Triangles.Counting
public import Mathlib.Algebra.Order.Chebyshev

@[expose] public section

open Finset SimpleGraph
open scoped Classical

namespace Erdos1034.Book

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- The real-valued adjacency indicator. -/
noncomputable def A (i j : V) : ℝ := if G.Adj i j then 1 else 0
noncomputable def D (i : V) : ℝ := ∑ j, A G i j
/-- Number of common neighbors of two vertices. -/
noncomputable def C (i j : V) : ℝ := ∑ k, A G i k * A G j k
/-- Sum a weight over ordered edges. -/
noncomputable def E (f : V → V → ℝ) : ℝ := ∑ i, ∑ j, A G i j * f i j
/-- Sum a weight over ordered triangles. -/
noncomputable def P (f : V → V → V → ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ k, (A G i j * A G j k * A G k i) * f i j k

omit [Fintype V] in
theorem A_sym (i j : V) : A G i j = A G j i := by simp only [A, G.adj_comm i j]
theorem C_sym (i j : V) : C G i j = C G j i := by simp only [C, mul_comm]

theorem E_swap (f : V → V → ℝ) : E G (fun i j => f j i) = E G f := by
  unfold E
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [A_sym G j i]

theorem P_rot (f : V → V → V → ℝ) :
    P G (fun i j k => f j k i) = P G f := by
  unfold P
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro i _
  ring

theorem P_edge (f : V → V → ℝ) :
    P G (fun i j _ => f i j) = E G (fun i j => C G i j * f i j) := by
  unfold E P C
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  simp only [sum_mul, mul_sum]
  apply sum_congr rfl
  intro k _
  rw [A_sym G k i]
  ring

theorem P_mono {f g : V → V → V → ℝ} (h : ∀ i j k, f i j k ≤ g i j k) :
    P G f ≤ P G g := by
  unfold P
  gcongr with i _ j _ k _
  · unfold A; positivity
  · exact h i j k

theorem E_mono {f g : V → V → ℝ} (h : ∀ i j, G.Adj i j → f i j ≤ g i j) :
    E G f ≤ E G g := by
  unfold E
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  by_cases hij : G.Adj i j <;> simp [A, hij, h]

theorem E_add (f g : V → V → ℝ) :
    E G (fun i j => f i j + g i j) = E G f + E G g := by
  simp only [E, mul_add, sum_add_distrib]

theorem E_sub (f g : V → V → ℝ) :
    E G (fun i j => f i j - g i j) = E G f - E G g := by
  simp only [E, mul_sub, sum_sub_distrib]

theorem E_scale (a : ℝ) (f : V → V → ℝ) :
    E G (fun i j => a * f i j) = a * E G f := by
  simp only [E, mul_left_comm _ a, mul_sum]

theorem P_add (f g : V → V → V → ℝ) :
    P G (fun i j k => f i j k + g i j k) = P G f + P G g := by
  simp only [P, mul_add, sum_add_distrib]

theorem D_degree (i : V) : D G i = G.degree i := by
  classical
  rw [degree_sum_if]
  simp only [D, A, Nat.cast_sum, apply_ite Nat.cast, Nat.cast_one, Nat.cast_zero]

theorem edge_total : E G (fun _ _ => 1) = 2 * (G.edgeSet.ncard : ℝ) := by
  classical
  have h := congrArg (Nat.cast : ℕ → ℝ) G.sum_degrees_eq_twice_card_edges
  simp only [E, mul_one]
  change ∑ i, D G i = _
  simpa only [D_degree, Nat.cast_sum, Nat.cast_mul,
    Nat.cast_ofNat, edgeFinset, Set.toFinset_card, Set.fintypeCard_eq_ncard] using h

theorem pair_cover (i j : V) : D G i + D G j ≤ Fintype.card V + C G i j := by
  have h := sum_le_sum (s := (univ : Finset V)) (g := fun k => 1 + A G i k * A G j k)
    (f := fun k => A G i k + A G j k) (by
      intro k _; unfold A; split_ifs <;> norm_num)
  simpa only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one, D, C] using h

theorem triple_cover (i j k : V) :
    D G i + D G j + D G k ≤ Fintype.card V + C G i j + C G j k + C G k i := by
  have h := sum_le_sum (s := (univ : Finset V))
    (g := fun x => 1 + A G i x * A G j x + A G j x * A G k x + A G k x * A G i x)
    (f := fun x => A G i x + A G j x + A G k x) (by
      intro x _; unfold A; split_ifs <;> norm_num)
  simpa only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one, D, C] using h

end Erdos1034.Book
