import GaussianModel.SteinbergForms.Sheets.GaloisClosure.Main
import GaussianModel.SteinbergForms.Sheets.GaloisClosure.FrobeniusClassWeil
import GaussianModel.SteinbergForms.Local.SpecialPoints.AlgebraicDirectionLines
import GaussianModel.SteinbergForms.Local.SpecialPoints.RationalDirections

noncomputable section

namespace SteinbergForms.Sheets
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass RankTwoForms Filter Topology SteinbergForms.Local
open SteinbergRankThree.Constants (Enlargement)
open SteinbergRankThree.Datum (ℓ)

variable [Datum] [SteinbergRankThree.Datum] {O : SteinbergRankThree.Origin} [Sheaves O.L] [Places O.L] [SteinbergForms.Legs.Claims O.W] {C : TrueCover O} [C.Large] {S : O.Stretch} {𝒱 𝒦 : Ultrafilter ℕ}
  {𝔊 : GroundField S 𝒱} {k E : Lin} [Tensor k] [Complete k] [IsRich k] [Tensor E] [Complete E] {Z : GaussianFoundations.Flow} {N : GaussianFoundations.Integers.Cover O.codes.Θ Z}
  {φ δ : Z} {s : Sheet N (𝔊.leg N) φ 𝒦} {𝓔 : Enlargement C.N k E} {I : Type}

variable (s) in
@[simps] def Sheet.below (pos : Z.pos φ = Real.log ℓ) {f : C.Z.Hom Z} (r : Maass.Legs.Restricts C.N N f.1) {j : SitedFieldEmbedding k 𝔊.K} {ξ : PartialFieldEmb C.N.field k} (point : 𝓔.Over ξ)
    (first : ∀ {ι : Type} [Finite ι] {X : O.L.Sub ι}, C.N.field X → j (ξ X) = 𝔊.leg C.N X) : s.Below 𝓔 :=
  ⟨pos, f.1, r, j, ξ, point, fun _ _ _ m => (𝔊.leg_restrict r m).trans (first (r.le m)).symm⟩

def fixedFamily (c : Choice) (o : Fin n) (V : GL (Fin n) ℚ_[ℓ]) ⦃P : Power 𝔊.K 𝒦⦄ (F : Fibre P) : CM.Label → SteinbergForms.Theta.Family P.V.K Address :=
  c.family P.V (fun _ => 1) fun m => linePt o V V⁻¹ (F.pt m)

variable {B : (s.twist δ).Below 𝓔} {γ : C.Z} {c : Choice} {x : CM.Special} {o : Fin n} {V : GL (Fin n) ℚ_[ℓ]} (lines : s.FromLines) (fix : c.Fixes x o V)
  (num : c.num = 𝔊.deep.num)
include lines fix num

variable (B γ) in
theorem exists_section : ∃ (π : Ideles.Idele x.K) (y : _), Ideles.pos (π : Ideles.Class x.K)⁻¹ = Real.log ℓ ∧
    (s.twist δ).Follows (fun l : CM.Label => (x.idele π * l.1, l.2)) (fun l => (CM.adicAt 𝔊.K 𝔊.deep.num ∅ l.1 x.frame l.2).comap (Subtype.val : Address → D)) y ∧
      ∀ {P : Power 𝔊.K 𝒦} {F : Fibre P} {b : B.Branch F}, Off (.range F.pt) Leaf.Roots.up → b.IsSpecial γ x Subtype.val y →
        b.IsSpecial γ x Subtype.val (fixedFamily c o V) := by
  obtain ⟨y, follows, same⟩ := fix.directs.exists_follows lines
  have z : (ℓ : ℚ_[ℓ]) ≠ 0 := mod_cast NeZero.ne ℓ
  obtain ⟨π, e⟩ := fix.idele (b := stretch o ℓ) (val_stretch o z ▸ Matrix.isDiag_diagonal _)
  refine ⟨π, y, ?_, .twist ?_ δ, fun off h p keeps l => (congrArg _ (SteinbergForms.Theta.Pattern.value_congr _ (same _ off l))).trans (h p keeps l)⟩
  · have : Ideles.inorm π = ℓ := by
      rw [← x.modulus_idele, e, c.modulus_adele, Units.val_mul, Units.val_mul, Matrix.det_units_conj, det_stretch o z, Padic.norm_p, inv_inv]
    simp [Ideles.pos_mk, this]
  rw [e, ← num]; convert follows; simp [Choice.adic]

variable (first : ∀ {ι : Type} [Finite ι] {X : O.L.Sub ι}, C.N.field X → B.j (B.ξ (C.N.act γ X)) = 𝔊.leg C.N X)
include first

end SteinbergForms.Sheets
