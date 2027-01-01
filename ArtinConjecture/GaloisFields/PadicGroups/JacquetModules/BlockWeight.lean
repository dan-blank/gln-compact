import Mathlib
import ArtinConjecture.GaloisFields.Families.Statements.Defs
import ArtinConjecture.GaloisFields.Statements.Hypotheses.Compatibility
import Functoriality.SmallRank.PadicGroups.JacquetModules.Admissibility
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical Pointwise Matrix
noncomputable section
namespace ArtinGaloisProofs.JacquetAdmissibility
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.LB LocalHarmonicAnalysis.Jac

variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem smooth' (σ : LocalCorrespondence.Irr x n) : SymplecticTransfer.Smooth (H := GL (Fin n) (Fv x.F x.v)) σ.π := σ.smooth

theorem irred' (σ : LocalCorrespondence.Irr x n) : SymplecticTransfer.Irred (H := GL (Fin n) (Fv x.F x.v)) σ.π := by
  have h := σ.irr
  refine ⟨?_, fun W hW => ?_⟩
  · by_contra c
    rw [not_nontrivial_iff_subsingleton] at c
    have : Subsingleton σ.V := c
    exact (h.toNontrivial.exists_pair_ne).elim fun a ⟨b, e⟩ =>
      e (Subrepresentation.toSubmodule_injective (Subsingleton.elim _ _))
  · rcases h.eq_bot_or_eq_top ⟨W, fun g v hv => hW g v hv⟩ with e | e
    · exact .inl (congrArg Subrepresentation.toSubmodule e)
    · exact .inr (congrArg Subrepresentation.toSubmodule e)

theorem admis' (σ : LocalCorrespondence.Irr x n) : SymplecticTransfer.Admis (H := GL (Fin n) (Fv x.F x.v)) σ.π :=
  LocalHarmonicAnalysis.admissible_of_smooth_irreducible_GL x.v σ.π (smooth' σ) (irred' σ)

abbrev D (x : LocalCorrespondence.LF) (n : ℕ) : LocalHarmonicAnalysis.Jac.JD x.v (Fin n) (GL (Fin n) (Fv x.F x.v)) := LocalHarmonicAnalysis.Jac.glD x.v (Fin n)

end ArtinGaloisProofs.JacquetAdmissibility
