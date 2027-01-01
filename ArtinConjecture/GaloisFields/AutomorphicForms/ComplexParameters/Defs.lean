import ArtinConjecture.GaloisFields.Statements.AutomorphicHypotheses.MultiplicityOneBaseChange
import ArtinConjecture.GaloisFields.AutomorphicForms.InfinitesimalCharacter.Main
import ArtinConjecture.GaloisFields.RealGroups.ArchimedeanParameter.Existence
import ArtinConjecture.GaloisFields.AutomorphicForms.SpanOfForm.CuspidalRepresentation
set_option autoImplicit false
open NumberField Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.F8B_inf

def ng (P : Multiset (ℤ × ℂ)) : Multiset (ℤ × ℂ) := P.map fun x => (-x.1, x.2)

variable {k : Type} [Field k] [NumberField k]

def pE (Q : ∀ w : InfinitePlace k, w.IsComplex → Multiset (ℤ × ℂ)) (e : k →+* ℂ) : Multiset (ℤ × ℂ) :=
  if hc : (InfinitePlace.mk e).IsComplex then
    (if e = (InfinitePlace.mk e).embedding then Q _ hc else ng (Q _ hc)) else 0

variable {n : ℕ}

def qC (π : AutomorphicRepresentationsGL.Cusp k (Fin n)) : ∀ w : InfinitePlace k, w.IsComplex → Multiset (ℤ × ℂ) :=
  fun w hw => π.parC ⟨w, hw⟩

theorem core (hn : 0 < n) (φ : RamanujanSelberg.G k n → ℂ) (hc : RamanujanSelberg.IsCuspForm φ) (hs : ArtinGalois.Aut.Sph φ) :
    ∃ π : AutomorphicRepresentationsGL.Cusp k (Fin n), π.Unitary ∧ (∀ w hw P, ArtinGalois.Aut.HasComplexLocalParameter w hw φ P ↔ P = qC π w hw) ∧
      (∀ τ l, RamanujanSelberg.HasInfinitesimalCharacter τ φ l → π.inf τ = l) ∧ ∃ χ : RamanujanSelberg.G k n → ℂ, RamanujanSelberg.IsCuspForm χ ∧ ArtinGalois.Aut.Sph χ ∧
        (∀ᶠ v in cofinite, ∀ a, RamanujanSelberg.Sat v φ a ↔ RamanujanSelberg.Sat v χ a) ∧ ∀ τ, RamanujanSelberg.HasInfinitesimalCharacter τ χ (π.inf τ) := by
  obtain ⟨e, hE⟩ := RamanujanSelberg.exists_adelicModelComparison k n
  obtain ⟨π, hu, hl⟩ := RamanujanSelberg.down k ⟨n, hn, φ, hc⟩
  obtain ⟨ψ, hψ, h0, -⟩ := RamanujanSelberg.upV k n π
  obtain ⟨hcχ, hsχ, hr⟩ := (ArtinGalois.AutomorphyLiftingGlobalData.toCusp_holds k n e hn hE).2 π hu ψ hψ h0
  have hev : ∀ᶠ v in cofinite, ∀ c, RamanujanSelberg.Sat v φ c ↔ RamanujanSelberg.Sat v (fun g => ψ (e g)) c :=
    (hs.and hsχ).mono fun v ⟨⟨a, ha⟩, ⟨a', ha'⟩⟩ => ArtinGaloisProofs.StepInfinitesimalCharacter.sat_iff e hE hl hψ h0 v ha ha'
  have hsp : ArtinGalois.Aut.SatakeSpan (fun g => ψ (e g)) = ArtinGalois.Aut.SatakeSpan φ := (ArtinGaloisProofs.StepInfinitesimalCharacter.sp_eq hs hsχ hev).symm
  have hR : ArtinGalois.AutomorphyLiftingGlobalData.Rel e φ π := by
    unfold ArtinGalois.AutomorphyLiftingGlobalData.Rel at hr ⊢
    rw [hsp] at hr
    exact hr
  refine ⟨π, hu, fun w hw P => ⟨fun h => ArtinGaloisProofs.StepInfinitesimalCharacter.eq_parC_of_parC e hE hR.1 w hw P h, ?_⟩,
    fun τ l h => hl.2 τ l h, _, hcχ, hsχ, hev,
    fun τ => (RamanujanSelberg.infE RamanujanSelberg.isoB k n e ψ τ _ hE).2 (RamanujanSelberg.fin_inf k n π ψ hψ τ)⟩
  rintro rfl
  exact ArtinGaloisProofs.StepInfinitesimalCharacter.parC_form_of_representation e hE hR.2 w hw

end ArtinGaloisProofs.F8B_inf
