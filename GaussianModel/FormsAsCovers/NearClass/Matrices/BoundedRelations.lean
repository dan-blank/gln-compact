import GaussianModel.FormsAsCovers.NearClass.Matrices.Module
import GaussianModel.FormsAsCovers.HallTheorem.GeneralOperators

noncomputable section
namespace FormsAsCovers.Near.Cells
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Filter Grand Grand.Variety
open GaussianFoundations.TestsBoundedBy (even odd)

variable {K F R F' G : Type} [OpField K] [OpField F] [OpField R] [OpField F'] [Consts K F] [Consts R F'] [AddCommGroup G] {C : Cells K F G} {t v w : G} {η : ℝ}
  {j : K →ₒ R} {φ : F →ₒ F'} {σ : F →+* R} {O : Set Site}

variable (C j φ) in
@[simps] abbrev map : Cells R F' G :=
  { C with
    V v := j (C.V v), p i := j (C.p i), e i := φ (C.e i), lies_V v := j.lies_iff.2 (C.lies_V v), lies_p i := j.lies_iff.2 (C.lies_p i)
    lies_e i := φ.lies_iff.2 (C.lies_e i), idem_V v := by rw [← map_mul, C.idem_V]
    idem_p i := by rw [← map_mul, C.idem_p] }

theorem Swaps.map (e : ∀ a, φ (emb K F a) = emb R F' (j a)) {i m θ} (h : C.Swaps i η m θ v w) : (C.map j φ).Swaps i η (j m) (j θ) v w := by
  obtain ⟨z, l, b⟩ := h.acts
  refine ⟨?_, ⟨j z, by simpa, b.mono fun k ⟨y, b⟩ => ⟨φ y, ?_⟩⟩, ?_⟩
  · simpa only [pairs, map_mul, map_sub, map_one, map_smul, j.rank_map] using (j.rank_map _).trans_le h.deg
  · rw [← φ.rank_map] at b
    simp only [pairs, map_mul, map_sub, map_smul, e] at b ⊢; simpa only [j.rank_map] using b
  · simpa only [pairs, map_mul, map_sub, map_one, map_smul, j.rank_map] using (j.rank_map _).trans_le h.symm

variable [PartialOrder G]

theorem Symmetric.map (h : C.Symmetric) (e : ∀ a, φ (emb K F a) = emb R F' (j a))
    (faithful : ∀ {z : R} {c : ℝ}, 0 ≤ c → (∀ᶠ i in C.thin, ‖φ (C.e i) * emb R F' z‖ ≤ c * ‖C.p i‖) → ‖z‖ ≤ c) : (C.map j φ).Symmetric where
  target i := by simpa [e] using congrArg φ (h.target i)
  pos := by simpa using h.pos
  nonneg n := h.nonneg fun z => n (by simp [z])
  narrow n p := by simpa [map_eq_zero_iff j j.injective] using h.narrow (fun z => n (by simp [z])) p
  faithful p k := faithful p (by simpa using k)
  sample {t _} n p := (h.sample (t := t) (fun z => n (by simp [z])) p).mono fun i ⟨c, l⟩ => ⟨j c, by simpa only [← map_mul, ← e, OpHom.rank_map] using l⟩
  swaps D _ l p := (h.swaps D l p).mono fun i ⟨m, θ, a, b⟩ => ⟨j m, j θ, by simpa using congrArg j a, fun q k => (b q k).map e⟩

variable (C j) in
def Extends : Prop := ∃ (F' : Type) (_ : OpField F') (_ : Consts R F') (_ : Serves R F') (φ : F →ₒ F'),
  (∀ a, φ (emb K F a) = emb R F' (j a)) ∧ (C.map j φ).Symmetric ∧ (C.map j φ).ShareGeRelativeRank

end FormsAsCovers.Near.Cells
