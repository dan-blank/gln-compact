import GaussianModel.RankTwo.Arithmetic.Stepanov.ResidueFields.LimitFields

noncomputable section
namespace RankTwoForms.Arithmetic.Legs.Residue
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass

variable {Λ : Legs} {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} {Q : Square Θ} [Q.Crossings] {P : SubField L}
  {𝒱 : Ultrafilter (ℕ × PrimePlace L)} (R : Λ.Residue Q P 𝒱) {ι : Type} [Finite ι]

instance : IsRich R.near.lin := R.near_isRich.isRich_lin

theorem far_toFar (X : (Λ.base Q P).lin.Sub ι) : R.far (Λ.toFar Q P X) = R.red ((Λ.base Q P).incl X) :=
  (R.far_eq _).trans (congrArg (R.red ·) (SubField.incl_inclusion ..))

variable [HasCopies L] [IsRich (Λ.base Q P).lin] {S : Surf (Λ.base Q P).lin} {T : Surf (Λ.far L).lin} (c : S.IsChange T (Λ.toFar Q P))

end RankTwoForms.Arithmetic.Legs.Residue
