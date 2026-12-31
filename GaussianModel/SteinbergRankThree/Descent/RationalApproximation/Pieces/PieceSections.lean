import GaussianModel.SteinbergRankThree.Descent.RationalApproximation.Cover.SparseSubsystems

noncomputable section
namespace SteinbergRankThree.Descent
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Hulls RankTwoForms

variable {K F : RankTwoForms.Ground} (e : K.Hom F) {Λ s ε : ℝ}

def Lies (X : Sys (Fun F.k)) (P : Sys (Fun K.k)) (s ε : ℝ) : Prop :=
  ∃ N R A, F.S.V.const N ∧ K.S.V.const R ∧ K.S.V.field A ∧ N ≤ Fun.map e.emb R ∧ sys N (Fun.map e.emb A) = X ∧ sys R A = P ∧
    Sparse (K.S.V.field.image (Fun.map e.emb)) N (Fun.map e.emb A) s ε

namespace Pieces

theorem field_map {Z : (Fun K.k).Sub Unit} (z : K.S.V.field Z) : F.S.V.field (Fun.map e.emb Z) := e.change.toChange_apply Z ▸ e.change.toChange.field z

theorem sys_map (R A : (Fun K.k).Sub Unit) : e.change.toChange.sys (sys R A) = sys (Fun.map e.emb R) (Fun.map e.emb A) :=
  (e.change.toChange_sys _).trans ((Sys.map_sys _ trivial trivial).trans (by simp))

section
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {k E : SubField Ω} {N A B C : Ω.Sub Unit} {M : Sys Ω}

def spill (X : Sys Ω) (k : SubField Ω) (Λ : ℝ) : ℝ := (X.raw k (2 * Λ) - X.raw k Λ) / Λ

end

variable {N : (Fun F.k).Sub Unit} {A B : (Fun K.k).Sub Unit} {T : Sys (Fun K.k)} {M : Sys (Fun F.k)}

abbrev wild (N : (Fun F.k).Sub Unit) (A : (Fun K.k).Sub Unit) : Sys (Fun F.k) := sys N (Fun.map e.emb A)

variable (N A B T M Λ s ε) in
structure Cut where
  (X Z : Sys (Fun F.k))
  R : Sys (Fun K.k)
  lies : Lies e X R s (ε * T.rank)
  x : X.IsSub F.S.V.const (e.change.toChange.sys T * wild e N A)
  z : Z.IsSub F.S.V.const (e.change.toChange.sys T * (wild e N A * M))
  r : R.IsSub K.S.V.const (T * sys ⊤ A)
  sub : (X * M).IsSub F.S.V.const Z
  size_x : (e.change.toChange.sys T * wild e N A).size - X.size ≤ (e.change.toChange.sys T * wild e N B).raw F.S.V.const (2 * Λ)
  size_z : (e.change.toChange.sys T * (wild e N A * M)).size - Z.size ≤ (e.change.toChange.sys T * (wild e N B * M)).raw F.S.V.const (2 * Λ)
  rank_r : R.rank ≤ T.rank * (rk B - rk A) + spill (e.change.toChange.sys T * wild e ⊤ B) F.S.V.const Λ
  rank_z : Z.rank ≤ (T.rank * ((wild e N A).rank - (wild e N B).rank) + spill (e.change.toChange.sys T * wild e ⊤ B) F.S.V.const Λ) * M.rank +
    spill (e.change.toChange.sys T * (wild e N B * M)) F.S.V.const Λ

end Pieces
end SteinbergRankThree.Descent
