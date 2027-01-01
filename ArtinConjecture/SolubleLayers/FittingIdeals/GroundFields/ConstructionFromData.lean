import ArtinConjecture.GaloisFields.Statements.GlobalData.Basic
import ArtinConjecture.SolubleLayers.FittingIdeals.BasicData.LocalRank
noncomputable section
namespace ArtinSoluble.R.Construct
open Filter Pointwise
open FrobeniusInertiaGalois₂ (Fld Gal mem_Gal Gal_anti isOpen_Gal)
open ArtinGalois.Data (I1 I2 I3 I4 I5 I6 I7 I8 I9 AuxiliaryFieldDatum ReflectionTowerDatum Kf LieOverSamePlace IsAbelianProPQuotient₂)
variable {p : ℕ} [hp : Fact p.Prime] {g : GQ}

theorem samePl_iff {A : Fld} {w v : QPlace} : LieOverSamePlace A w.ideal v.ideal ↔ ∃ g ∈ Gal A, g • v = w := by
  refine ⟨fun h => (FrobeniusInertiaGalois₂.trans_primes A v.ideal w.ideal h.symm).imp fun g k => ⟨k.1, QPlace.ext k.2.symm⟩, ?_⟩
  rintro ⟨g, hg, rfl⟩
  refine Ideal.ext fun x => ?_
  rw [Ideal.mem_under, Ideal.mem_under, QPlace.smul_ideal, Ideal.mem_pointwise_smul_iff_inv_smul_mem, FrobeniusInertiaGalois₂.smul_alg (inv_mem hg)]

variable {d1 : I1} {d2 : I2 d1} {d3 : I3 p d1 d2} {d4 : I4 d3} {d5 : I5 d4} {d6 : I6 d5} {d7 : I7 d6} {d8 : I8 d7} {d9 : I9 d8}
  {d10 : AuxiliaryFieldDatum d9}

end ArtinSoluble.R.Construct
