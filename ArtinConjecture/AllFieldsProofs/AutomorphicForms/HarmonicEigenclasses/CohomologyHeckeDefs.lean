import Mathlib
import ArtinConjecture.GaloisFields.Statements.CuspidalCohomology.Basic
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ThetaMeasures
structure NumberFieldWithRank where
  K : DworkFamily.St.Fld
  [nf : NumberField K]
  N : ℕ
attribute [instance] NumberFieldWithRank.nf
end ThetaMeasures
namespace ThetaMeasures.ZCoh
section coh
variable (L : ThetaMeasures.NumberFieldWithRank)
abbrev FiniteAdelicGL₁₀ : Type := GL (Fin L.N) (FiniteAdeleRing (𝓞 L.K) L.K)
variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
end coh

section hecke
variable (L : ThetaMeasures.NumberFieldWithRank) {M : Type} [AddCommGroup M] [Module ℂ M]
def comp (g : FiniteAdelicGL₁₀ L) (w : RamanujanSelberg.Pl L.K) : Matrix (Fin L.N) (Fin L.N) (w.adicCompletion L.K) := fun a b => (g.val a b) w
def ev (w : RamanujanSelberg.Pl L.K) (j : ℕ) (a : Multiset ℂ) : ℂ := (Real.sqrt (RamanujanSelberg.q w) : ℂ) ^ (j * (L.N - j)) * a.esymm j
end hecke
end ThetaMeasures.ZCoh
