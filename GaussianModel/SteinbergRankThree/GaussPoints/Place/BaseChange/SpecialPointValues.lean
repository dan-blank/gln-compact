import GaussianModel.SteinbergRankThree.GaussPoints.Place.Basic

noncomputable section
namespace SteinbergRankThree.Gauss.Setting
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology RankTwoForms RankTwoForms.ValuedField

variable [Datum] {Z : Flow} {K : Lin} [Tensor K] [Complete K] {W : Weil Z} {σ : Action Z K} {𝓜 : Model W σ} {x : Place W σ} {𝓢 : Setting 𝓜 x}
  {ι μ : Type} [Finite ι] [Finite μ] {y : CMPoint} {A B : 𝓢.F.Sub ι} {X Y : x.L.Sub ι} {A' : 𝓢.F.Sub μ} {X' : x.L.Sub μ} {C D : 𝓢.F.Sub Unit}
  {U V : x.L.Sub Unit}

namespace Takes

theorem unique (a : 𝓢.Takes y A X) (b : 𝓢.Takes y A Y) : X = Y := 𝓢.incl.eq_iff.1 (a.val.symm.trans b.val)

theorem rk_eq (a : 𝓢.Takes y A X) : rk X = rk A := by rw [← 𝓢.incl.rk_eq, ← a.val, (𝓢.val y).rk_eq]

theorem mono (a : 𝓢.Takes y A X) (b : 𝓢.Takes y B Y) (l : A ≤ B) : X ≤ Y := by simpa [a.val, b.val] using (𝓢.val y).mono l

theorem dist_le (a : 𝓢.Takes y A X) (b : 𝓢.Takes y B Y) : dist X Y ≤ dist A B := by
  rw [← 𝓢.incl.dist_eq, ← a.val, ← b.val]; apply (𝓢.val y).dist_le

protected theorem on {S} (a : 𝓢.Takes y A X) (o : On S A) : On S X := 𝓢.incl.on_iff.1 (a.val ▸ (𝓢.val y).on o)

protected theorem pi {A : μ → 𝓢.F.Sub ι} {X : μ → x.L.Sub ι} (a : ∀ i, 𝓢.Takes y (A i) (X i)) : 𝓢.Takes y (.pi A) (.pi X) :=
  fun Ω _ _ e ξ o k => by simp [a _ Ω e ξ o k]

protected theorem prod (a : 𝓢.Takes y A X) (b : 𝓢.Takes y A' X') : 𝓢.Takes y (A.prod A') (X.prod X') :=
  fun Ω _ _ e ξ o k => by simp [a Ω e ξ o k, b Ω e ξ o k]

protected theorem pow (a : 𝓢.Takes y C U) : 𝓢.Takes y (C.pow ι) (U.pow ι) := fun Ω _ _ e ξ o k => by simp [a Ω e ξ o k]

protected theorem perm (a : 𝓢.Takes y A X) (g) : 𝓢.Takes y (perm g A) (perm g X) := fun Ω _ _ e ξ o k => by simp [a Ω e ξ o k]

theorem image_of_rk (a : 𝓢.Takes y A X) (f : x.L.Map ι μ) (r : rk ((𝓢.const.onMap f).image A) ≤ rk (f.image X)) :
    𝓢.Takes y ((𝓢.const.onMap f).image A) (f.image X) := fun Ω _ _ e ξ o k =>
  ξ.eq_of_ge (by rw [e.map_image, ← a Ω e ξ o k]; exact ξ.image_le (o.toPPoint.graph f) A) (r.trans (e.rk_eq _).ge)

protected theorem image (a : 𝓢.Takes y A X) {f : x.L.Map ι μ} (i : Function.Injective f) : 𝓢.Takes y ((𝓢.const.onMap f).image A) (f.image X) :=
  a.image_of_rk f (by rw [Lin.Map.rk_image_eq (f := f) (h := i), a.rk_eq]; apply Lin.Map.rk_image_le)

protected theorem preimage (a : 𝓢.Takes y A X) {f : x.L.Map μ ι} (s : Function.Surjective f) :
    𝓢.Takes y ((𝓢.const.onMap f).preimage A) (f.preimage X) := fun Ω _ _ e ξ o k => by
  rw [e.map_preimage, ← a Ω e ξ o k]; exact ξ.map_preimage (o.toPPoint.graph f) A 
    ((Lin.Map.surjective_iff _).2 (by simpa [f.surjective_iff.1 s] using (e.map_image (f := f) (X := ⊤)).symm))

end Takes

namespace Regular

protected theorem pi {A : μ → 𝓢.F.Sub ι} (a : ∀ i, 𝓢.Regular (A i)) : 𝓢.Regular (.pi A) := fun y f => ⟨_, .pi fun i => (a i y f).choose_spec⟩

protected theorem prod (a : 𝓢.Regular A) (b : 𝓢.Regular A') : 𝓢.Regular (A.prod A') := fun y f => ⟨_, (a y f).choose_spec.prod (b y f).choose_spec⟩

protected theorem pow (a : 𝓢.Regular C) : 𝓢.Regular (C.pow ι) := fun y f => ⟨_, (a y f).choose_spec.pow⟩

protected theorem perm (a : 𝓢.Regular A) (g) : 𝓢.Regular (perm g A) := fun y f => ⟨_, (a y f).choose_spec.perm g⟩

protected theorem image (a : 𝓢.Regular A) {f : x.L.Map ι μ} (i : Function.Injective f) : 𝓢.Regular ((𝓢.const.onMap f).image A) :=
  fun y f => ⟨_, (a y f).choose_spec.image i⟩

protected theorem preimage (a : 𝓢.Regular A) {f : x.L.Map μ ι} (s : Function.Surjective f) : 𝓢.Regular ((𝓢.const.onMap f).preimage A) :=
  fun y f => ⟨_, (a y f).choose_spec.preimage s⟩

end Regular

end SteinbergRankThree.Gauss.Setting
