import ArtinConjecture.AllFields.EveryField.PatchedComplexes.FixedField.Basic
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Sh.FixedFieldPlaces
open _root_.ArtinAllFields.Cx Function Filter
open ArtinSoluble hiding eps
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} (D : Num F) {S : F.Lev} (fx : ∀ v ∈ S.primes, ∃ P, v = F.prime (.ofQ p P))
include fx

theorem lev_fixed (m) : D.lev S m = D.lev S 0 := Set.image_congr fun v h => by obtain ⟨P, rfl⟩ := fx v h; simp only [Num.pl, D.gen_const]

end ArtinAllFields.EF.Sh.FixedFieldPlaces
