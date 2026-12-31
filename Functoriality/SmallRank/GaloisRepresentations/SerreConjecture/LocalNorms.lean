import Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.KummerCocycles
import Functoriality.SmallRank.ClassFieldTheory.LocallyAlgebraic.CharacterPeriods
import Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Chebotarev
import Functoriality.SmallRank.GaloisRepresentations.AbelianSurfaces.QuadraticEndomorphism
import Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleRankTwo.OrdinaryRepresentations
import Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.UnramifiedQuotient
section
open scoped Matrix Pointwise Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField PadicInt Filter
open WeilDeligneTheory WeilDeligneTheory.F ClassFieldsTheory ClassFieldsTheory.LT ClassFieldsTheory.LA
open EllipticTateModule (IsOpenKernelHom IsValuationRingOf ez zO)
open TotallyRealModularity.P.H (zp)
noncomputable section
namespace TotallyRealModularity.H.r
variable {l : ℕ} [hl : Fact l.Prime] {ζ : ℕ → Qb}
lemma norm_eq_prod_cosetRep {x y : Pt} {j : Qb →+* Ql l} {e : x.K →+* Ql l} {e' : y.K →+* Ql l} (h : T.Emb x j e) (h' : T.Emb y j e')
    (hl : x.IsLocalExtension y) {D' : Subgroup x.D} [Fintype (x.D ⧸ D')] (hD : ∀ g : x.D, g ∈ D' ↔ (g : G) ∈ y.D) {γ : G → PadicHodge.Γ l}
    (hγ : ∀ g ∈ x.D, PadicHodge.res j (γ g) = g) (b : y.K) : e (x.nm y b) = ∏ t : x.D ⧸ D', γ (ot t) (e' b) := by
  obtain ⟨f, hf⟩ := (liesOver_inclusion_of_le hl).ex
  have ec := emb_comp h h' hl.1 hf
  let _ := f.toAlgebra
  have := hf.fin
  let _ : Algebra x.K (Ql l) := e.toAlgebra
  have : CharZero x.K := e.charZero
  have mH : ∀ g ∈ x.D, γ g ∈ PadicHodge.localGaloisComap j x.k x.P := fun g hg => by
    rw [PadicHodge.localGaloisComap, Subgroup.mem_comap, hγ g hg]; exact hg
  let s : x.D ⧸ D' → (y.K →ₐ[x.K] Ql l) := fun t => ⟨(γ (ot t) : Ql l →+* Ql l).comp e', fun a =>
    (congrArg (γ (ot t)) (ec a)).trans ((mem_decompositionSubgroup_iff_fixes h).1 (mH _ (cosetRep_mem t)) a)⟩
  rw [localNorm_eq₂ hl.1 hf]
  refine (Algebra.norm_eq_prod_embeddings x.K (Ql l) b).trans (Fintype.prod_bijective s ⟨fun t t' H => ?_, fun σ => ?_⟩ _ _
    fun _ => rfl).symm
  · have : (γ (ot t))⁻¹ * γ (ot t') ∈ PadicHodge.localGaloisComap j y.k y.P := (mem_decompositionSubgroup_iff_fixes h').2 fun a => by
      have : γ (ot t) (e' a) = γ (ot t') (e' a) := DFunLike.congr_fun H a
      rw [AlgEquiv.mul_apply, ← this]; exact (γ (ot t)).symm_apply_apply _
    rw [PadicHodge.localGaloisComap, Subgroup.mem_comap, map_mul, map_inv, hγ _ (cosetRep_mem _), hγ _ (cosetRep_mem _)] at this
    rw [← t.out_eq', ← t'.out_eq']
    exact QuotientGroup.eq.2 ((hD _).2 this)
  · obtain ⟨d, hd⟩ := ext_emb h' σ.toRingHom fun b r hb => by
      obtain ⟨a, ha⟩ := rng h.2.1 r
      obtain rfl : f a = b := e'.injective (by rw [ec, ha, hb])
      exact (σ.commutes a).trans (ec a).symm
    have m : d ∈ PadicHodge.localGaloisComap j x.k x.P := (mem_decompositionSubgroup_iff_fixes h).2 fun a => by rw [← ec, ← hd]; exact (σ.commutes a).trans (ec a).symm
    obtain ⟨k, e1⟩ := QuotientGroup.mk_out_eq_mul D' ⟨PadicHodge.res j d, m⟩
    refine ⟨((⟨PadicHodge.res j d, m⟩ : x.D) : x.D ⧸ D'), AlgHom.ext fun b => ?_⟩
    have k1 : γ (k : x.D) ∈ PadicHodge.localGaloisComap j y.k y.P := by
      rw [PadicHodge.localGaloisComap, Subgroup.mem_comap, hγ _ (k : x.D).2]; exact (hD _).1 k.2
    have : γ (ot ((⟨PadicHodge.res j d, m⟩ : x.D) : x.D ⧸ D')) = d * γ (k : x.D) := ((PadicHodge.trans l).inj j).1 (by
      rw [hγ _ (cosetRep_mem _), map_mul, hγ _ (k : x.D).2, ot, e1]; rfl)
    refine Eq.trans ?_ (hd b).symm
    change γ (ot _) (e' b) = _
    rw [this, AlgEquiv.mul_apply, (mem_decompositionSubgroup_iff_fixes h').1 k1]
end TotallyRealModularity.H.r
end
end
section
open scoped Matrix Pointwise Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField PadicInt Filter
open EllipticTateModule (IsOpenKernelHom IsValuationRingOf ez zO)
open TotallyRealModularity.P.H
open TotallyRealModularity.FontaineLaffaille.h (Tm)
noncomputable section
namespace TotallyRealModularity.H.r
variable {l : ℕ} [hl : Fact l.Prime] {ζ : ℕ → Qb}
instance chr : CharP (kl l) l := (CharP.charP_iff_prime_eq_zero Fact.out).2 (by
  rw [← map_natCast (residue (Ol l))]; exact LocalLiftingRing.res_eq_zero.2 (by simpa using LocalLiftingRing.norm_natCast_lt_one_and_ne_zero.1))
def zk (l : ℕ) [Fact l.Prime] : ZMod l →+* kl l := ZMod.castHom dvd_rfl _
lemma natCast_val_eq_zmodEmbedding (a : ZMod l) : (a.val : kl l) = zk l a := by rw [zk, ZMod.castHom_apply, ZMod.cast_eq_val]
lemma residue_cyclotomic_eq_zmodEmbedding (g : G) : residue _ (eo l g) = zk l (eb l g) := (residue_padicInt _).trans (natCast_val_eq_zmodEmbedding _)
variable {D : Subgroup G}
def hm {ψ : G → (Ol l)ˣ} (h : IsOpenKernelHom D ψ) : D →* (Ol l)ˣ := MonoidHom.mk' (fun g => ψ g) fun a b => h.1 _ a.2 _ b.2
variable {F : Fld} {P : Ideal Zb} {ψ : G → (Ol l)ˣ} {f : G → kl l}
end TotallyRealModularity.H.r
end
end
section
open scoped Matrix Pointwise Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField PadicInt Filter
open EllipticTateModule (IsOpenKernelHom IsValuationRingOf ez zO)
open TotallyRealModularity.FontaineLaffaille.h (Tm)
noncomputable section
namespace TotallyRealModularity.H.r
variable {l : ℕ} [hl : Fact l.Prime] {ζ : ℕ → Qb}
section tri
variable {k : Type} [Field k] {D : Subgroup G}
lemma eig {ρ : Rep 2 k} (h : ¬ Irr D ρ) : ∃ v : Fin 2 → k, v ≠ 0 ∧
    ∀ g ∈ D, v 0 * ((ρ g).val *ᵥ v) 1 = v 1 * ((ρ g).val *ᵥ v) 0 := by
  simp only [Irr, not_forall, not_or] at h
  obtain ⟨V, st, n0, n1⟩ := h
  obtain ⟨v, hv, v0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot n0
  refine ⟨v, v0, fun g hg => by_contra fun n => n1 (eq_top_iff.2 fun u _ => ?_)⟩
  have hw := st g hg v hv
  generalize (ρ g).val *ᵥ v = w at *
  have d := mul_inv_cancel₀ (sub_ne_zero.2 n)
  generalize (v 0 * w 1 - v 1 * w 0)⁻¹ = x at d
  convert V.add_mem (V.smul_mem ((u 0 * w 1 - u 1 * w 0) * x) hv) (V.smul_mem ((v 0 * u 1 - v 1 * u 0) * x) hw) using 1
  ext i; fin_cases i <;> simp
  · linear_combination -u 0 * d
  · linear_combination -u 1 * d
def Tri (S : Subfield k) (D : Subgroup G) (ρ : Rep 2 k) : Prop := ∃ (Z : GL (Fin 2) k) (a b d : G → k), ∀ g ∈ D,
  (ρ g).val * Z.val = Z.val * !![a g, b g; 0, d g] ∧ b g / d g ∈ S
lemma tri0 [CharP k l] {ρ : Rep 2 k} (h : ¬ Irr D ρ) (o : ∀ g ∈ D, ∀ i j, (ρ g).val i j ∈ (⊥ : Subfield k)) :
    Tri ⊥ D ρ := by
  obtain ⟨v, v0, hv⟩ := eig h
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hv
  by_cases v1 : v 1 = 0
  · have : v 0 ≠ 0 := fun e => v0 (by ext i; fin_cases i <;> simpa)
    refine ⟨1, fun g => (ρ g).val 0 0, fun g => (ρ g).val 0 1, fun g => (ρ g).val 1 1, fun g hg =>
      ⟨?_, div_mem (o g hg _ _) (o g hg _ _)⟩⟩
    have : (ρ g).val 1 0 = 0 := by simpa [v1, this] using hv g hg
    ext i j; fin_cases i <;> fin_cases j <;> simp [this]
  obtain ⟨s, hs⟩ : ∃ s, v 0 = s * v 1 := ⟨v 0 / v 1, by field_simp⟩
  have e : ∀ g ∈ D, (ρ g).val 0 0 * s + (ρ g).val 0 1 = s * ((ρ g).val 1 0 * s + (ρ g).val 1 1) := fun g hg =>
    mul_left_cancel₀ (mul_ne_zero v1 v1) (by have := hv g hg; rw [hs] at this; linear_combination -this)
  by_cases m : s ∈ (⊥ : Subfield k)
  · refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero !![s, 1; 1, 0] (by simp), fun g => (ρ g).val 1 0 * s + (ρ g).val 1 1,
      fun g => (ρ g).val 1 0, fun g => (ρ g).val 0 0 - s * (ρ g).val 1 0, fun g hg =>
      ⟨?_, div_mem (o g hg _ _) (sub_mem (o g hg _ _) (mul_mem m (o g hg _ _)))⟩⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, e g hg]
  · have fr := fun {x : k} => Subfield.mem_bot_iff_pow_eq_self k l (x := x)
    refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero !![s, s ^ l; 1, 1] (by
      simpa [sub_eq_zero, eq_comm] using fun e => m (fr.2 e)), fun g => (ρ g).val 1 0 * s + (ρ g).val 1 1,
      fun _ => 0, fun g => (ρ g).val 1 0 * s ^ l + (ρ g).val 1 1, fun g hg => ⟨?_, by simp⟩⟩
    have e' := congrArg (· ^ l) (e g hg)
    simp only [add_pow_char, mul_pow, fun i j => fr.1 (o g hg i j)] at e'
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, e g hg, e']
end tri
lemma tri {D : Subgroup G} {ρ : Rep 2 (kl l)} (h : ¬ Irr D ρ) (o : OvP D ρ) : Tri ⊥ D ρ := by
  obtain ⟨Y, o⟩ := o
  have c : ∀ v, Y.val *ᵥ Y⁻¹.val *ᵥ v = v := fun v => by rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
  obtain ⟨Z, a, b, d, H⟩ := tri0 (l := l) (D := D) (ρ := fun g => Y⁻¹ * ρ g * Y) (fun i => h fun V st => by
    rcases i (V.comap (Matrix.mulVecLin Y.val)) (fun g hg v hv => by
      change Y.val *ᵥ _ ∈ V
      rw [Units.val_mul, Units.val_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, c]
      exact st g hg _ hv) with e | e
    · refine Or.inl (eq_bot_iff.2 fun v hv => ?_)
      have : Y⁻¹.val *ᵥ v ∈ V.comap (Matrix.mulVecLin Y.val) := (c v).symm ▸ hv |> fun x : Y.val *ᵥ _ ∈ V => x
      rw [e, Submodule.mem_bot] at this
      rw [← c v, this, Matrix.mulVec_zero]; rfl
    · refine Or.inr (eq_top_iff.2 fun v _ => ?_)
      have : Y⁻¹.val *ᵥ v ∈ V.comap (Matrix.mulVecLin Y.val) := e ▸ Submodule.mem_top
      exact c v ▸ (this : Y.val *ᵥ _ ∈ V)) o
  refine ⟨Y * Z, a, b, d, fun g hg => ⟨?_, (H g hg).2⟩⟩
  rw [Units.val_mul, mul_assoc Y.val, ← (H g hg).1]
  simp [← mul_assoc]
end TotallyRealModularity.H.r
end
end
