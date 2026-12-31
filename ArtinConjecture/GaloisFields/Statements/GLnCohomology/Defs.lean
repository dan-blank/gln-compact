import Mathlib
import ArtinConjecture.GaloisFields.Statements.CuspidalCohomology.Basic
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGalois.ZCoh
structure NumberFieldOddRank where
  K : DworkFamily.St.Fld
  [nf : NumberField K]
  N : ℕ
  odd : Odd N
attribute [instance] NumberFieldOddRank.nf
section coh
variable (L : NumberFieldOddRank)
abbrev FiniteAdelicGL₁₂ : Type := GL (Fin L.N) (FiniteAdeleRing (𝓞 L.K) L.K)
def iK : GL (Fin L.N) L.K →* FiniteAdelicGL₁₂ L := Matrix.GeneralLinearGroup.map (algebraMap L.K (FiniteAdeleRing (𝓞 L.K) L.K))
variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
def LevelFunctions₂ (U : Subgroup (FiniteAdelicGL₁₂ L)) : Submodule R (FiniteAdelicGL₁₂ L → M) where
  carrier := {f | ∀ u ∈ U, ∀ g, f (g * u) = f g}
  add_mem' {f f'} hf hf' u hu g := by simp only [Pi.add_apply, hf u hu g, hf' u hu g]
  zero_mem' u _ g := rfl
  smul_mem' r f hf u hu g := by simp only [Pi.smul_apply, hf u hu g]
def LevelFunctionsRep (U : Subgroup (FiniteAdelicGL₁₂ L)) (σ : Representation R (GL (Fin L.N) L.K) M) :
    Representation R (GL (Fin L.N) L.K) (LevelFunctions₂ L (R := R) (M := M) U) where
  toFun γ :=
    { toFun := fun f => ⟨fun g => σ γ (f.1 ((iK L γ)⁻¹ * g)), fun u hu g => by
        show σ γ (f.1 _) = σ γ (f.1 _)
        rw [← mul_assoc]; exact congrArg _ (f.2 u hu _)⟩
      map_add' := fun f f' => Subtype.ext (funext fun g => map_add _ _ _)
      map_smul' := fun r f => Subtype.ext (funext fun g => map_smul _ _ _) }
  map_one' := LinearMap.ext fun f => Subtype.ext (funext fun g => by simp)
  map_mul' γ γ' := LinearMap.ext fun f => Subtype.ext (funext fun g => by simp [mul_assoc])
end coh

section hecke
variable (L : NumberFieldOddRank) {M : Type} [AddCommGroup M] [Module ℂ M]
def comp (g : FiniteAdelicGL₁₂ L) (w : RamanujanSelberg.Pl L.K) : Matrix (Fin L.N) (Fin L.N) (w.adicCompletion L.K) := fun a b => (g.val a b) w
def IsProd (U : Subgroup (FiniteAdelicGL₁₂ L)) (Uw : ∀ w : RamanujanSelberg.Pl L.K, Subgroup (GL (Fin L.N) (w.adicCompletion L.K))) : Prop :=
  (∀ g : FiniteAdelicGL₁₂ L, g ∈ U ↔ ∀ w, ∃ h ∈ Uw w, h.val = comp L g w) ∧ ∀ᶠ w in cofinite, Uw w = RamanujanSelberg.KO w L.N
def ev (w : RamanujanSelberg.Pl L.K) (j : ℕ) (a : Multiset ℂ) : ℂ := (Real.sqrt (RamanujanSelberg.q w) : ℂ) ^ (j * (L.N - j)) * a.esymm j
def Lev (U : Subgroup (FiniteAdelicGL₁₂ L)) (Uw : ∀ w : RamanujanSelberg.Pl L.K, Subgroup (GL (Fin L.N) (w.adicCompletion L.K)))
    (S : Set (RamanujanSelberg.Pl L.K)) : Prop :=
  IsProd L U Uw ∧ S.Finite ∧ (∀ w ∉ S, Uw w = RamanujanSelberg.KO w L.N) ∧
    (∀ w, IsOpen (Uw w : Set (GL (Fin L.N) (w.adicCompletion L.K))) ∧ IsCompact (Uw w : Set (GL (Fin L.N) (w.adicCompletion L.K)))) ∧
    ∃ w, ∀ k ∈ Uw w, ∀ m : ℕ, 0 < m → k ^ m = 1 → k = 1
end hecke

def DatumTotallyComplex : Prop := ∀ {B : ArtinGalois.Fam.Base} (D : ArtinGalois.Fam.Datum B), IsTotallyComplex D.K
section shift
variable (L : NumberFieldOddRank)
def RegAlgX (f : RamanujanSelberg.Form L.K) (x : ℝ) : Prop := ∀ τ : L.K →+* ℂ, ∃ l, RamanujanSelberg.HasInfinitesimalCharacter τ f.φ l ∧ l.Nodup ∧
  ∀ z ∈ l, ∃ m : ℤ, z + (x : ℂ) = m + ((f.n : ℂ) - 1) / 2
def shift (w : RamanujanSelberg.Pl L.K) (x : ℝ) (a : Multiset ℂ) : Multiset ℂ := a.map (· * ((RamanujanSelberg.q w ^ (-x) : ℝ) : ℂ))
def TwistedRegAlgConjugateExists : Prop := ∀ (f : RamanujanSelberg.Form L.K) (x : ℝ), f.n = L.N → ArtinGalois.Aut.Sph f.φ → RegAlgX L f x →
  ∀ τ : ℂ ≃+* ℂ, ∃ f' : RamanujanSelberg.Form L.K, f'.n = L.N ∧ ArtinGalois.Aut.Sph f'.φ ∧ RegAlgX L f' x ∧
    (∀ (s : L.K →+* ℂ) l, RamanujanSelberg.HasInfinitesimalCharacter s f.φ l → RamanujanSelberg.HasInfinitesimalCharacter ((τ : ℂ →+* ℂ).comp s) f'.φ l) ∧
    ∀ w a, RamanujanSelberg.Sat w f.φ a → ∃ a', RamanujanSelberg.Sat w f'.φ a' ∧ ∀ j, τ (ev L w j (shift L w x a)) = ev L w j (shift L w x a')
end shift
end ArtinGalois.ZCoh
