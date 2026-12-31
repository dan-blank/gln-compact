import ArtinConjecture.AllFields.RigidSpaces.RieszPowers
noncomputable section
namespace ArtinAllFields.GaloisLifts.WordAlgebraLifts
open CategoryTheory IsLocalRing
variable {B R α α' β : Type} [CommRing B] [CommRing R]

variable (R) in
def mon : FreeMonoid α →* FreeAlgebra R α := FreeMonoid.lift (FreeAlgebra.ι R)

def chg (g : B →+* R) : FreeAlgebra B α →+* FreeAlgebra R α :=
  letI := g.toAlgebra; (FreeAlgebra.lift B (FreeAlgebra.ι R (X := α))).toRingHom

def form (ψ : B →+* R) (u : FreeMonoid α → R) : FreeAlgebra B α →ₛₗ[ψ] R :=
  letI := ψ.toAlgebra; let l := (FreeAlgebra.basisFreeMonoid B α).constr ℕ u; ⟨l.toAddHom, l.map_smul⟩

structure Mod (R α β : Type) [CommRing R] where
  H : ℤ → ModuleCat.{0} R
  Z : α → ∀ i, Module.End R (H i)
  T : β → ∀ i, Module.End R (H i)

namespace Mod
variable (M : Mod B α β)

abbrev E : Type := ∀ i, Module.End B (M.H i)

def act : FreeAlgebra B α →ₐ[B] M.E := FreeAlgebra.lift B M.Z

def ker : Submodule B (FreeAlgebra B α) := LinearMap.ker M.act.toLinearMap

protected structure Finite : Prop where
  finite : ∀ i, Module.Finite B (M.H i)
  bounded : ∃ b : ℤ, ∀ i, b < |i| → Subsingleton (M.H i)

def map (g : B →+* R) : Mod R α β :=
  letI := g.toAlgebra; ⟨fun i => .of R (TensorProduct B R (M.H i)), fun a i => (M.Z a i).baseChange R, fun b i => (M.T b i).baseChange R⟩

def Ext (M' : Mod R α β) (g : B →+* R) : Prop := letI := g.toAlgebra; ∃ e : ∀ i, TensorProduct B R (M.H i) ≃ₗ[R] M'.H i,
  (∀ a i, (e i).conj ((M.Z a i).baseChange R) = M'.Z a i) ∧ ∀ b i, (e i).conj ((M.T b i).baseChange R) = M'.T b i

variable {M} in
def Ext.hom {M' : Mod R α β} {g : B →+* R} (X : M.Ext M' g) : M.E →+* M'.E := letI := g.toAlgebra
  RingHom.pi fun i => (X.choose i).conjRingEquiv.toRingHom.comp ((Module.End.baseChangeHom B R (M.H i)).toRingHom.comp (Pi.evalRingHom _ i))

end Mod

section
variable {𝔼 : Type} [Ring 𝔼] [Algebra R 𝔼]

def Val (ε f : 𝔼) (r : R) : Prop := ε * f * ε = r • ε

variable (R) [IsLocalRing R]

end

end ArtinAllFields.GaloisLifts.WordAlgebraLifts
