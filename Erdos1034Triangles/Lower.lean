module

public import Erdos1034Triangles.Book

@[expose] public section

open Filter Finset SimpleGraph
open scoped Classical

namespace Erdos1034

theorem count_common {V : Type*} [Fintype V] (G : SimpleGraph V) (i j : V) :
    Book.C G i j = ((univ.filter (fun k => G.Adj i k ∧ G.Adj j k)).card : ℝ) := by
  classical
  simp only [Book.C, card_filter, Nat.cast_sum]
  apply sum_congr rfl
  intro k _
  unfold Book.A
  split_ifs <;> norm_num <;> tauto

end Erdos1034
