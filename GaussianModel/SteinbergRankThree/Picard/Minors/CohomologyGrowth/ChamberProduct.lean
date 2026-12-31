import GaussianModel.SteinbergRankThree.Picard.Minors.BuildingPowers

noncomputable section

namespace SteinbergRankThree.Picard.Minors

open Half Vertex Function Filter Topology

variable [Datum] {ι κ κ' : Type} {x : κ → Pt ι} {z : Pt ι} {f : Pt ι → ℝ}

namespace Count

def colour (u : Vertex) : Fin 3 := ⟨u.type.val, u.type.val_lt⟩

@[simp] theorem colour_corner (k) : colour (corner 1 k) = k := by simp [colour, type_corner, Fin.ext_iff]

@[simp] theorem colour_smul (γ : Γ) (u : Vertex) : colour (γ • u) = colour u := by simp [colour, smul_vertex, type_smul]

variable [Fintype ι]

variable [Fintype κ] [DecidableEq κ] [Nonempty ι]

end SteinbergRankThree.Picard.Minors.Count
