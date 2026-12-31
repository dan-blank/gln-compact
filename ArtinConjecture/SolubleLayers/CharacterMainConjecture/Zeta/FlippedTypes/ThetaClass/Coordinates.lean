import ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.ThetaClass.Defs
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.HeckeSeries.Gauss
import ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Adele

noncomputable section
namespace ArtinSoluble.C.Zeta.Flip.ThetaClass
open NumberField IsDedekindDomain Filter Topology Matrix
open Z.K hiding Pl emb psi
variable {k F n : Type} [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F] [Fintype n] [DecidableEq n]
  (β : Module.Basis n k F) (b : (Af k)ˣ)
  (P S : Set (Pl k))
open Ad (ev val)

open Classical

def sl (z : F × F) (v : Pl F) : F := if v.under (𝓞 k) ∈ P then z.2 else z.1

def Cong (M : ℕ) (z z' : F × F) : Prop := ∀ v ∈ ov F S, v.valuation F (sl P z v - sl P z' v) ≤ v.valuation F M

variable {P S}

theorem mk_eq {x y : n → Af k} {m : k} : y ∈ box S x m ↔ (y : _ ⧸ Ad.boxGrp n S m) = x :=
  Ad.sub_mem_box.symm.trans (QuotientAddGroup.eq_iff_sub_mem (N := Ad.boxGrp n S m)).symm

variable {R : Type} [NormedField R] [CompleteSpace R]

end ArtinSoluble.C.Zeta.Flip.ThetaClass
