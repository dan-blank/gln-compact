import GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.HalvesExistence.Main
import GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.HalvesExistence.BigPolytope
import GaussianModel.FormsAsCovers.MainTheorem.Diagonal.ShtukaModels.TotalSpaceSymmetry

noncomputable section

namespace FormsAsCovers.Summit

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Filter Topology Set Far.Halves Counted NumberField
open Grand.Limit (IsConvex majorant)
open scoped Grand.Volume

namespace Far.Halves

variable {P P' Q ι : Type} {d d' n : ℕ} [FormsAsCovers.Graph.Meets d P] [FormsAsCovers.Graph.Meets d' P'] [Limit.Divisors Q] {W : Counted P} {W' : Counted P'} {L : Lin} [World L] [Arith L]
  [HasField n] [NeZero n] {𝓖 : Grand.Setting L n} [Fintype ι]

theorem Core.shares {A : W.Atlas} {B : W'.Atlas} {Y : B.Places Q} {F : Diagonal.True.Fibred 𝓖 A.model Unit} {F' : Diagonal.True.Fibred 𝓖 Y.model ι} {i π K}
    {c : Core F F' i π K} {f : W.Hom W'.toSource} (e : c.change = f.change) (val : ∀ p ψ, Y.val p (f.exp ψ) = W.val (π p) ψ) {m k} {ψ : (A.piece m).V}
    (mem : f.exp ψ ∈ (B.piece k).V) : c.Shares m ψ :=
  ⟨k, ⟨_, mem⟩, e ▸ (congrArg _ ((A.piece m).x ψ)).trans ((f.change_x _).trans ((B.piece k).x ⟨_, mem⟩).symm), (val · ψ)⟩

def someSplit {H : W.Fibres 𝓖 ι} {C A} : Split H C A := Classical.ofNonempty

variable (W) in
def same : W.Hom W.toSource where
  emb := .id _
  exp := .id _
  injective _ _ := id
  const _ := by simp
  small := tendsto_id.congr fun _ => funext fun _ => (Finset.image_id.symm.trans (Finset.image_congr fun _ _ => Op.graph_inj.1 (by simp)))
  mono h := by convert! h; exact funext fun _ => Op.graph_inj.1 (by simp)

theorem same_hom : (same W).change.hom = .id _ := Laurent.Generates.ext W.scalars.generates fun
  | .inl a => ((same W).change_emb a).trans (congrArg (Variety.emb _ W.F) (Op.graph_inj.1 (by simp [same])))
  | .inr ψ => (same W).change_x ψ

end Far.Halves

namespace Total

open Twin (π)

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] [IsPrincipalIdealRing (𝓞 (Fld n))] [Graph.IsGauss (Fld n)] {𝓖 : Grand.Setting L n}
  {𝓗 : Grand.Setting L (Graph.base n)} {S : Surface L n} {T : Total 𝓖 𝓗 S}

theorem exp_fibre (full : T.IsFull) (ψ) : full.hom.exp ψ (some true) = 0 := by simp [Core.IsFull.hom, Powers.expMap]

namespace HasSquare

variable (h : T.HasSquare)


def beside (i : Fin 2) : Beside (W := T.counted) (W' := h.counted) h.full.fibres h.fibres i (h.hom i) :=
  have left (ψ b) : Square.expo 𝓖 𝓗 S (u := 1) i ψ (.at' i b) = ψ b := by
    simp only [Square.expo, Powers.expMap, AddMonoidHom.mk'_apply, Finset.sum_apply]
    exact (Fintype.sum_eq_single b fun _ k => Pi.single_eq_of_ne' (mt (congrArg Sigma.fst) k) _).trans (Pi.single_eq_same ..)
  ⟨rfl, fun X m => ⟨X, m, h.full.same_wide _ _ m⟩, .mk' (fun ψ b => ψ (.at' i b)) fun _ _ => rfl, (funext <| left ·),
    fun ψ => sub_eq_zero.2 (left (fun b => ψ (.at' i b)) (some true)).symm, fun ψ => (left ..).trans (exp_fibre h.full ψ)⟩

variable {h} {A₀ : T.counted.Atlas} {B : h.counted.Atlas} (k : h.Above A₀ B)

abbrev Above.pairs : B.Places (Twin T.under) := { k.model with val := val T, unit := unit }

end HasSquare

end Total

end FormsAsCovers.Summit
