import AnabelianGeometry.Foundations.Algebra.FrobeniusModels.GeometricModel
import AnabelianGeometry.Foundations.FundamentalGroups.Sections.Semi

noncomputable section

namespace PadicSections
namespace G
namespace WordOperators

open TruncatedWittModel HzMdG PsiSemilinearData

variable {W : Type} [CommRing W] {p : W} {ι : Type} [Fintype ι] {q : ℕ} [NeZero q]

def psiL (G : Geo W p ι q) (hA : G.IsGeometricModel) (κ : ℕ) : Module.End (PowerQuotientRing W p κ) (G.A κ) where
  toFun := psi (G.D κ)
  map_add' a b := (SemilinearSection.semi_holds _ q (G.D κ) a b 0).1
  map_smul' c a := by
    obtain ⟨h1, -⟩ := hA
    simp only [Algebra.smul_def, RingHom.id_apply]
    conv_lhs => rw [← h1 κ c]
    exact (SemilinearSection.semi_holds _ q (G.D κ) a 0 _).2

def hp (G : Geo W p ι q) (κ : ℕ) (d : ι → Fin q) : G.A κ := ∏ i, G.H κ i ^ ((d i : ℕ))

def tw (G : Geo W p ι q) (κ : ℕ) (u : List (ι → Fin q)) : Module.End (PowerQuotientRing W p κ) (G.A κ) :=
  u.foldl (fun B d => G.T d κ * B) 1

end WordOperators
end G
end PadicSections
