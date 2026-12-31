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
section
variable {F k : ℕ → Type} [∀ j, Field (F j)] [∀ j, Field (k j)] {W : ∀ j, LeveledPartitionPartyModel (F j)} (S : Sys W b k) (E : Emb ι κ)
def Sys.emb (x : S.X ι) : S.X κ := S.op (ι := ι.mul E.ν) (fun j => mx (k j) (E.e j)) (S.cp 1 x)
theorem Sys.rename_embedding (g x) : S.ren g (S.emb E x) = S.emb E (S.ren g x) := by
  rw [Sys.emb, Sys.emb, S.rename_operator_comm _ _ (IsQuasiIsomorphism₂.mx E.inj E.sim), S.rename_copy_eq_copy_mul, S.copy_rename₂]; simp
end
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
theorem GlobalLocalConeSystem.reduction_matrixOfMap (W : GlobalLocalConeSystem A b F) (v : Win F) {e : ∀ j, ι.ι j → κ.ι j} (q : IsQuasiIsomorphism₂ (k := fun j => (v j).k) fun j => mx _ (e j)) (x) :
    W.red v (W.S.op (fun j => mx _ (e j)) x) = (W.Z v).op (fun j => mx _ (e j)) (W.red v x) := by
  simpa only [up, map_functionMatrix] using W.red_int v ι κ (fun j => mx _ (e j)) (by simpa only [map_functionMatrix] using q) x
theorem GlobalLocalConeSystem.red_cast (W : GlobalLocalConeSystem A b F) (v : Win F) (t : Mat (fun _ => ℤ) κ ι) (q : IsQuasiIsomorphism₂ (k := fun j => (v j).k) fun j => intCastMatrix₂ _ (t j)) (x) :
    W.red v (W.S.op (fun j => intCastMatrix₂ _ (t j)) x) = (W.Z v).op (fun j => intCastMatrix₂ _ (t j)) (W.red v x) := by
  simpa only [up, up_cast] using W.red_int v ι κ (fun j => intCastMatrix₂ _ (t j)) (by simpa only [up_cast] using q) x
theorem GlobalLocalConeSystem.cast_mem (W : GlobalLocalConeSystem A b F) {H} (hH : Bud b H) (t : Mat (fun _ => ℤ) κ ι) (C : ℝ) (q : IsQuasiIsomorphism₂ (k := F.L) fun j => intCastMatrix₂ _ (t j))
    (le : ∀ᶠ j in (b.U : Filter ℕ), ∀ x y, |(t j x y : ℝ)| ≤ Real.exp (C * H j)) (x) :
    W.S.op (fun j => intCastMatrix₂ _ (t j)) x ∈ W.K H κ ↔ x ∈ W.K H ι := by
  have := W.int_mem H ι κ (fun j => intCastMatrix₂ _ (t j)) C hH (by simpa only [up, up_cast] using q) (le.mono fun j l a' a σ => by
    simpa [intCastMatrix₂] using l a' a) x
  simpa only [up, up_cast] using this
theorem GlobalLocalConeSystem.emb_mem (W : GlobalLocalConeSystem A b F) (E : Emb ι κ) {H} (hH : Bud b H) {x} (hx : x ∈ W.K H ι) : W.S.emb E x ∈ W.K H κ := (W.indexEmbedding_matrix_mem (ι := ι.mul E.ν) hH (IsQuasiIsomorphism₂.mx E.inj E.sim) _).2 (W.cp_mem _ _ _ _ hH _ hx)
theorem GlobalLocalConeSystem.red_emb (W : GlobalLocalConeSystem A b F) (E : Emb ι κ) (v x) : W.red v (W.S.emb E x) = (W.Z v).emb E (W.red v x) := by
  rw [Sys.emb, W.reduction_matrixOfMap (ι := ι.mul E.ν) v (IsQuasiIsomorphism₂.mx E.inj E.sim), W.red_cp]; rfl
instance (H) : CountableInterFilter (Most b F H) := by unfold Most; infer_instance
namespace Look
open Sight
variable {W : GlobalLocalConeSystem A b F} {W₀ : GlobalLocalConeSystem A b Rat} {S : Sight b F} (L : Look W W₀ S)
theorem off_red {t : S.Mat κ ι} {θ : PeriodBoundConeSystems.Mat F.L κ ι} (q : Tame t) (o : Off t fun j p => (θ j).map (S.σ j p)) (x) :
    L.act t (L.red x) = L.red (W.S.op θ x) := by rw [← L.act_off _ _ q o, L.act_red _ (q.off o)]
def emb (E : Emb ι κ) (y : L.Y ι) : L.Y κ := L.act (ι := ι.mul E.ν) (fun j _ => mx ℂ (E.e j)) (L.cp 1 y)
theorem emb_red (E : Emb ι κ) (x) : L.emb E (L.red x) = L.red (W.S.emb E x) := by
  rw [emb, L.cp_red]
  exact L.off_red (Tame.mx (ι := ι.mul E.ν) (e := fun j _ => E.e j) (E.inj.mono fun _ a _ => a) E.sim).1
    (.of_eq (.of_forall fun _ _ => (map_functionMatrix _ _).symm)) _
theorem emb_fam (E : Emb ι κ) {y} (h : (L.φ ι).In y) : (L.φ κ).In (fun p => W₀.S.emb E (y p)) ∧
    L.emb E ((L.φ ι).fam y) = (L.φ κ).fam fun p => W₀.S.emb E (y p) := by
  have t := Tame.mx (S := S) (ι := ι.mul E.ν) (e := fun j _ => E.e j) (E.inj.mono fun _ a _ => a) E.sim
  have c : ∀ (R : Type) [CommRing R] j, intCastMatrix₂ R (mx ℤ (E.e j)) = mx R (E.e j) := fun R _ j => map_functionMatrix (Int.castRingHom R) _
  have := L.act_fam (ι.mul E.ν) κ (fun j => mx ℤ (E.e j)) _ (by simpa only [c] using t.1) (by simpa only [c] using t.2)
    (L.copy_family ι E.ν 1 y h).1
  simp only [c] at this
  exact ⟨this.1, by rw [emb, (L.copy_family ι E.ν 1 y h).2]; exact this.2⟩
end Look

end PeriodBoundConeSystems
