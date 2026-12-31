import ArtinConjecture.AllFields.Assembly.UniformAnnihilator
import ArtinConjecture.AllFields.Assembly.PrincipalSeries.ModelComparison
import ArtinConjecture.AllFields.Chains.BarComparison
import ArtinConjecture.AllFields.Assembly.StageAnnihilator.LocalUnits
import ArtinConjecture.AllFields.Complexes.OrdinaryChains.Stages.LocalReciprocity
import ArtinConjecture.AllFields.Complexes.OrdinaryChains.GlobalReciprocity.ClassFieldTheory
import ArtinConjecture.AllFields.GaloisPoints.LargeLevels
import ArtinConjecture.AllFields.GaloisPoints.TriangularAlgebra
import ArtinConjecture.SolubleLayers.SelmerGroups.Representations.Basic
noncomputable section
open scoped Classical
namespace ArtinAllFields.Top.Const
open ArtinSoluble NumberField Filter
open ArtinAllFields.Cx (Af Pl part)
open ArtinAllFields.Cx.Lc (evU)
open ArtinSoluble.C.Zeta (pl)
open ArtinSoluble.C.Zeta.ArtinReciprocity (pt place_surjective₂)

variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} (S : F.Lev) (K L : IntermediateField ℚ Qb) [NumberField K] [NumberField L]

def cast : (Af K)ˣ →* (Af L)ˣ := if h : K = L then by subst h; exact .id _ else 1

@[simp] theorem cast_self : cast K K = .id _ := dif_pos rfl

variable {K}

def pick (v : Pl K) : QPlace := Function.surjInv (f := pl K) (by apply place_surjective₂) v

@[simp] theorem pl_pick_eq_self (v : Pl K) : pl K (pick v) = v := Function.surjInv_eq _ v

variable (F) in
def prime (v : Pl K) : F.Prime := F.prime (.ofQ p (pick v))

variable (hK : F.K = .ofField p K)
include hK

theorem ev {P : ℕ → ∀ (L : IntermediateField ℚ Qb) [NumberField L], Prop} (h : ∀ m, P m K) : ∀ᶠ m in NatHyperfilter, P m (F.field m) :=
  (F.field_const hK).mono fun m e => by subst e; exact h m

theorem exists_frob (P : QPlace) : ∃ g : GQ, (Place.ofQ p P).IsFrob F.G (ofAbsGaloisRat p g) ∧ DworkFamily.St.IsFrob K P.ideal g⁻¹ := by
  obtain ⟨g, hg⟩ : ∃ g, WeilDeligneTheory.IsDeg K P.ideal g (-1) := ⟨_, (WeilDeligneTheory.weil.phi (pt K P)).2.1 ▸ WeilDeligneTheory.isDeg_deg (WeilDeligneTheory.weil.phi (pt K P)).1⟩
  refine ⟨g, StageFunctoriality.isFrob_seq ((F.field_const hK).mono fun m e => by subst e; exact C.Zeta.ArtinReciprocity.isFrob hg), ?_⟩
  have : WeilDeligneTheory.IsDeg K P.ideal g⁻¹ 1 := hg.inv
  exact WeilDeligneTheory.frob_iff.2 this
end ArtinAllFields.Top.Const
