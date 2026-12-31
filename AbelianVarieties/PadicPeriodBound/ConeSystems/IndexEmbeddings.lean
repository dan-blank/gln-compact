import AbelianVarieties.PadicPeriodBound.ConeSystems.TameInverse
import AbelianVarieties.PadicPeriodBound.ConeSystems.LetterStatements
import AbelianVarieties.PadicPeriodBound.HeightLimitLattices.Cones.ProductsAndReading
import AbelianVarieties.PadicPeriodBound.HeightLimitLattices.UniformVariables.Laws

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace PeriodBoundConeSystems
open AbcFoundations HCone HeightLimitLattices
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N
variable {b : Base} {ι κ μ ν : ExponentialSizeIndexSets b}

section
variable {F k : ℕ → Type} [∀ j, Field (F j)] [∀ j, Field (k j)] {W : ∀ j, LeveledPartitionPartyModel (F j)} (S : Sys W b k)
theorem Sys.op_congr {θ θ' : Mat k κ ι} (q : IsQuasiIsomorphism₂ θ) (h : ∀ᶠ j in (b.U : Filter ℕ), θ j = θ' j) : S.op θ = S.op θ' := (S.op_nr _ _ q (.of_eq h)).symm
theorem Sys.op_bij {θ : Mat k κ ι} (q : IsQuasiIsomorphism₂ θ) : Function.Bijective (S.op θ) := by
  obtain ⟨φ, a, -, c⟩ := q.inv
  refine ⟨(S.op_iso θ q).1.injective, fun y => ⟨S.op φ y, ?_⟩⟩
  rw [← S.op_mul _ _ q a, S.op_nr _ _ IsQuasiIsomorphism₂.one c, S.op_one]
theorem Sys.rename_congr_of_eventually_eq {g g' : ℕ → GG Name} (h : ∀ᶠ j in (b.U : Filter ℕ), g j = g' j) (x : S.X ι) : S.ren g x = S.ren g' x := by
  rw [← S.rename_one₂ (g * g'⁻¹) (h.mono fun j a => by simp [a]) (S.ren g' x), ← S.ren_mul, inv_mul_cancel_right]
theorem Sys.rename_copy_eq_copy_mul (ρ : RenamingFamily ν) (g) (x : S.X ι) : S.ren g (S.cp ρ x) = S.cp (fun j q => g j * ρ j q) x := by
  simpa [S.rename_one₂ 1 (.of_forall fun _ => rfl)] using S.rename_copies_rename₂ ρ g 1 x
theorem Sys.copy_rename₂ (ρ : RenamingFamily ν) (g) (x : S.X ι) : S.cp ρ (S.ren g x) = S.cp (fun j q => ρ j q * g j) x := by
  simpa [S.rename_one₂ 1 (.of_forall fun _ => rfl)] using S.rename_copies_rename₂ ρ 1 g x
theorem Tight.congr {z z' : ∀ j, ι.ι j → (W j).M.F} (t : Tight W z) (h : ∀ᶠ j in (b.U : Filter ℕ), z j = z' j) : Tight W z' := fun ε e =>
  (t ε e).imp fun _ a => by filter_upwards [a, h] with j a h using h ▸ a
theorem Sys.par_congr {z z' : ∀ j, ι.ι j → (W j).M.F} (t : Tight W z) (h : ∀ᶠ j in (b.U : Filter ℕ), z j = z' j) :
    S.par z = S.par z' := dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (tendsto_nhds_unique (S.par_dist _ _ t (t.congr h))
  (tendsto_const_nhds.congr' (h.mono fun j a => by simp [a]))))
end
structure Emb (ι κ : ExponentialSizeIndexSets b) where
  ν : ExponentialSizeIndexSets b
  e : ∀ j, ι.ι j × ν.ι j → κ.ι j
  inj : ∀ᶠ j in (b.U : Filter ℕ), Function.Injective (e j)
  sim : (ι.mul ν).Sim κ
variable {A : Arith} {F : Fld}
theorem Par.tight {z : ∀ j, ι.ι j → A.M.F} (h : Par b z) : Tight (fun _ => A.toLeveledPartitionPartyModel) z := fun ε e =>
  let ⟨C, h⟩ := h; (uniform_variable_laws.2.2 C ε e).imp fun _ k => h.mono fun j a s => by
    obtain ⟨⟨c, x, p, q⟩, n⟩ := a s
    rw [q] at n ⊢; exact k ℚ A.toLeveledPartitionPartyModel x c p n
theorem up_cast {L ι κ k : Type} [Field L] [CommRing k] (f : 𝓞 L →+* k) (t : Matrix κ ι ℤ) : (intCastMatrix₂ (𝓞 L) t).map f = intCastMatrix₂ k t := by
  ext; simp [intCastMatrix₂]
theorem GlobalLocalConeSystem.indexEmbedding_matrix_mem (W : GlobalLocalConeSystem A b F) {H} (hH : Bud b H) {e : ∀ j, ι.ι j → κ.ι j} (q : IsQuasiIsomorphism₂ (k := F.L) fun j => mx _ (e j)) (x) :
    W.S.op (fun j => mx _ (e j)) x ∈ W.K H κ ↔ x ∈ W.K H ι := by
  have := W.int_mem H ι κ (fun j => mx _ (e j)) 0 hH (by simpa only [up, map_functionMatrix] using q) (.of_forall fun j a' a σ => by
    unfold mx; split_ifs <;> simp) x
  simpa only [up, map_functionMatrix] using this
theorem GlobalLocalConeSystem.red_cast (W : GlobalLocalConeSystem A b F) (v : Win F) (t : Mat (fun _ => ℤ) κ ι) (q : IsQuasiIsomorphism₂ (k := fun j => (v j).k) fun j => intCastMatrix₂ _ (t j)) (x) :
    W.red v (W.S.op (fun j => intCastMatrix₂ _ (t j)) x) = (W.Z v).op (fun j => intCastMatrix₂ _ (t j)) (W.red v x) := by
  simpa only [up, up_cast] using W.red_int v ι κ (fun j => intCastMatrix₂ _ (t j)) (by simpa only [up_cast] using q) x
theorem GlobalLocalConeSystem.cast_mem (W : GlobalLocalConeSystem A b F) {H} (hH : Bud b H) (t : Mat (fun _ => ℤ) κ ι) (C : ℝ) (q : IsQuasiIsomorphism₂ (k := F.L) fun j => intCastMatrix₂ _ (t j))
    (le : ∀ᶠ j in (b.U : Filter ℕ), ∀ x y, |(t j x y : ℝ)| ≤ Real.exp (C * H j)) (x) :
    W.S.op (fun j => intCastMatrix₂ _ (t j)) x ∈ W.K H κ ↔ x ∈ W.K H ι := by
  have := W.int_mem H ι κ (fun j => intCastMatrix₂ _ (t j)) C hH (by simpa only [up, up_cast] using q) (le.mono fun j l a' a σ => by
    simpa [intCastMatrix₂] using l a' a) x
  simpa only [up, up_cast] using this
instance (H) : CountableInterFilter (Most b F H) := by unfold Most; infer_instance

end PeriodBoundConeSystems
