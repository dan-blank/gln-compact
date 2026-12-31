import GaussianModel.SteinbergRankThree.Descent.Flat.Defs
import GaussianModel.SteinbergRankThree.Descent.RuledSurface.Identification
import GaussianModel.RankTwo.Multipliers.Nagata.TermClasses

noncomputable section

namespace SteinbergRankThree.Descent.Pads
open GaussianFoundations GaussianFoundations.Galois Maass Hodge Filter

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {V : Hodge.Variety Ω} {K : RankTwoForms.Ground} (σ : Same V K) {X Y : Sys Ω} {u : ℕ → ℕ}

variable (V) in
abbrev family (t : Tendsto u (hyperfilter ℕ) atTop) : Family V :=
  ⟨hyperfilter ℕ, fun n => max (u n : ℝ) 1, fun _ => by positivity,
    tendsto_atTop_mono (fun _ => le_max_left ..) (tendsto_natCast_atTop_atTop.comp t), Nat.hyperfilter_le_atTop, by simp, inferInstance⟩

abbrev image (X : Sys Ω) : Sys (RankTwoForms.Fun K.k) := X.map σ.emb.toPPoint

theorem over_image (x : X.Over V.const V.field) : (image σ X).Over K.S.V.const K.S.V.field :=
  x.map _ V.le (fun _ c => (σ.const (V.le c)).2 c) fun _ a => σ.field.2 ⟨_, a, rfl⟩

theorem image_mul (x : X.Over V.const V.field) (y : Y.Over V.const V.field) : image σ (X * Y) = image σ X * image σ Y := Sys.map_mul _ V.le x y

theorem image_pow (x : X.Over V.const V.field) (m : ℕ) : image σ (X ^ m) = image σ X ^ m := Sys.map_pow _ V.le x m

theorem const_iff (C : (RankTwoForms.Fun K.k).Sub Unit) : K.S.V.const C ↔ ∃ N, V.const N ∧ σ.emb N = C := by
  refine ⟨fun c => ?_, fun ⟨N, n, e⟩ => e ▸ (σ.const (V.le n)).2 n⟩
  obtain ⟨N, n, rfl⟩ := σ.field.1 (K.S.V.le c)
  exact ⟨N, (σ.const n).1 c, rfl⟩

end SteinbergRankThree.Descent.Pads
