import Target
import Mathlib

abbrev HexCounterexample.V := Fin 30

def HexCounterexample.grid : SimpleGraph HexCounterexample.V :=
  chandrakarHexagonalGrid 3 3

/-- Zero-based indices of the paper labels in axial vertex order. -/
def HexCounterexample.vertex (i : Fin 30) : HexCounterexample.V :=
  (![23, 19, 15, 11, 7, 3, 0, 27, 24, 20, 16, 12, 8, 4, 1,
     28, 25, 21, 17, 13, 9, 5, 2, 29, 26, 22, 18, 14, 10, 6] : Fin 30 → Fin 30) i

private theorem vertex_injective : Function.Injective HexCounterexample.vertex := by
  decide +kernel

noncomputable def HexCounterexample.vertexEquiv : Fin 30 ≃ HexCounterexample.V :=
  Equiv.ofBijective HexCounterexample.vertex
    (Finite.injective_iff_bijective.mp vertex_injective)

open private chandrakarForwardEdge from Target

instance HexCounterexample.gridAdjDecidable : DecidableRel HexCounterexample.grid.Adj := by
  intro x y
  unfold HexCounterexample.grid chandrakarHexagonalGrid
  dsimp
  unfold chandrakarForwardEdge
  infer_instance

def HexCounterexample.neighbors : Fin 30 → List (Fin 30) := ![
  [3, 4],
  [4, 5],
  [5, 6],
  [0, 7],
  [0, 1, 8],
  [1, 2, 9],
  [2, 10],
  [3, 11],
  [4, 11, 12],
  [5, 12, 13],
  [6, 13, 14],
  [7, 8, 15],
  [8, 9, 16],
  [9, 10, 17],
  [10, 18],
  [11, 19],
  [12, 19, 20],
  [13, 20, 21],
  [14, 21, 22],
  [15, 16, 23],
  [16, 17, 24],
  [17, 18, 25],
  [18, 26],
  [19, 27],
  [20, 27, 28],
  [21, 28, 29],
  [22, 29],
  [23, 24],
  [24, 25],
  [25, 26]]

theorem HexCounterexample.adj_table :
    ∀ i j, HexCounterexample.grid.Adj (HexCounterexample.vertex i) (HexCounterexample.vertex j)
      ↔ j ∈ HexCounterexample.neighbors i := by
  decide +kernel

def HexCounterexample.labelledGrid : SimpleGraph (Fin 30) where
  Adj i j := j ∈ HexCounterexample.neighbors i
  symm := ⟨by
    change ∀ i j : Fin 30, j ∈ HexCounterexample.neighbors i → i ∈ HexCounterexample.neighbors j
    decide +kernel⟩
  loopless := ⟨by
    change ∀ i : Fin 30, i ∉ HexCounterexample.neighbors i
    decide +kernel⟩

noncomputable def HexCounterexample.graphIso : HexCounterexample.labelledGrid ≃g HexCounterexample.grid where
  toEquiv := HexCounterexample.vertexEquiv
  map_rel_iff' := HexCounterexample.adj_table _ _
