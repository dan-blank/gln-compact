import ArtinConjecture.AllFields.EveryField.Companions.ContinuationOrder
import ArtinConjecture.AllFieldsProofs.EveryField.ContinuationAlongMaps.ReferenceMeasureUnit
import ArtinConjecture.AllFieldsProofs.EveryField.ContinuationAlongMaps.ScalarCancellation
import ArtinConjecture.AllFieldsProofs.EveryField.ContinuationAlongMaps.ScalarRules
import ArtinConjecture.AllFieldsProofs.EveryField.ContinuationAlongMaps.ArcContinuation
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical Matrix PowerSeries
namespace ArtinAllFieldsProofs.OverconvergentValueMap
open ArtinAllFields.EF ArtinAllFields.EF.Companions₂
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter Topology IsLocalRing MC
open ArtinSoluble.L.Loc (Z2 Curve)
open ArtinSoluble.L.Blk (weilToGalois recip primeUnit₂)
open ArtinSoluble.C.Rec (CompletedUnramifiedIntegers)
open An (HolOn IsPt)
open LocalAtP (OfType IsOrd V2)
open scoped An
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] [NeZero N] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [HasQuad K] {𝒯 : Torus K} {t : Bool} {C : CompleteFieldOverPadicComplex p}
  {Λ : Type} [CommRing Λ] [IsCNL Λ] [PComplete p Λ] {m : Emb p K → ℤ}
variable [Algebra (Z2 p) Λ] {Λ' : Type} [CommRing Λ'] [IsCNL Λ'] [PComplete p Λ'] [Algebra (Z2 p) Λ'] {j : CompletedUnramifiedIntegers p K →+* Λ} {M : Loc.Model 𝔈 K} {w : Fin N → ℤ}
  {ω a : Λ} {θ : 𝒯.E.𝔸 Λ} {b : ℤ} {k : ℕ} {γ : Path 𝒯 t C m}

theorem of_map [IsDomain Λ] (h : Continues t j M w ω (a • θ) b)
    (ne : a ≠ 0) (anti : StrictAnti w) (hi : High t m w) (φ : Λ →+* Λ') [IsLocalHom φ] (z2 : φ.comp (algebraMap (Z2 p) _) = algebraMap _ _)
    {ι : Λ' →+* C} (pt : IsCoefficientCompatiblePoint (φ.comp j) ι) (o : HasOrderLEAlong M w (φ ω) (𝒯.E.spec φ θ) ι γ k) : HasOrderLEAlong M w ω θ (ι.comp φ) γ k := by
  classical
  letI : NormedAlgebra ℚ_[p] C.C := .restrictScalars ℚ_[p] ℂ_[p] C.C
  have hz : ∀ z : Z2 p, φ (algebraMap _ Λ z) = algebraMap _ Λ' z := fun z => RingHom.congr_fun z2 z
  have pι : IsPoint ι := pt.point
  have p1 : IsCoefficientCompatiblePoint j (ι.comp φ) :=
    ⟨⟨pι.comp φ, fun z => by rw [RingHom.comp_apply, hz, pt.z2]⟩, fun x => by simpa using pt.wi x⟩
  have pφ : IsPoint (ι.comp φ) := pι.comp φ
  let AC : FiniteBanachAlgebra C := ⟨C.C⟩
  obtain ⟨F, -, -, b0, l0, c0, -, sc0, ov0, -⟩ := h.ext (fun _ => b) (fun _ _ => le_rfl) C AC (ι.comp φ) p1
  have ov0' : (l0 * θ).IsOver := by
    rw [mul_smul_comm] at ov0
    exact isOver_of_smul ne ov0
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  let i0 : Fin N := ⟨N - 1, by omega⟩
  have wle : ∀ i, w i0 ≤ w i := fun i => anti.antitone (Fin.le_def.2 (by have := i.isLt; simp only [i0]; omega))
  have hb1 : ∀ i, 1 ≤ w i + (1 - w i0) := fun i => by linarith [wle i]
  have hb1m : ∀ σ ∈ cmType K t, 1 - w i0 ≤ m σ := fun σ hσ => by linarith [hi σ hσ i0]
  obtain ⟨lu, cu, hsc⟩ := An.exists_isScal_reference M t Λ C.C C.C 𝒯.S anti hb1
  have scu := hsc (ι.comp φ) p1.toIsPt
  have hu := exists_isUnit_mu_referenceFunction (Λ := Λ) M t 𝒯.S w
  have ovu : (lu * θ).IsOver := isOver_of_scal sc0 scu hu ov0'
  obtain ⟨g', f', ⟨hg', hf', b', l', c', hb', sc', -, ev'⟩, gne, nd⟩ := o
  refine ⟨g', f', ⟨hg', hf', 1 - w i0, lu, _, hb1m, scu, ovu, ?_⟩, gne, nd⟩
  have href : ∀ x : GL (Fin N) K, φ (An.ref Λ w x) = An.ref Λ' w x := fun x => by
    unfold An.ref; split_ifs <;> simp [hz]
  have hmu : ∀ α, 𝒯.E.spec φ (Op.mu M t 𝒯.S Λ (algebraMap Λ (𝒯.E.𝔸 Λ) ∘ An.ref Λ w) α) =
      Op.mu M t 𝒯.S Λ' (algebraMap Λ' (𝒯.E.𝔸 Λ') ∘ An.ref Λ' w) α := by
    intro α
    rw [Edge.spec, An.map_mu (Edge.isHom_id 𝒯.E) (fun _ _ => rfl) φ hz (An.MeasureScalarRules.cont_algebraMap (isCont_referenceFunction_maximalIdeal w))
      ((Function.support_comp_subset (map_zero _) _).trans (referenceFunction_support w))]
    congr 1
    funext x
    simp only [Function.comp, IsScalarTower.algebraMap_apply Λ (Iwasawa Λ 𝒯.G) (𝒯.E.𝔸 Λ), Edge.map_algebraMap]
    simp [← IsScalarTower.algebraMap_apply, href]
  have htn : (⇑ι ∘ An.ref Λ' w) = (⇑(ι.comp φ) ∘ An.ref Λ w) := funext fun x => congrArg ι (href x).symm
  obtain ⟨α, uα⟩ := hu
  set μ := Op.mu M t 𝒯.S Λ (algebraMap Λ (𝒯.E.𝔸 Λ) ∘ An.ref Λ w) α with hμ
  obtain ⟨r, or⟩ := scu.isOver
  obtain ⟨r', or'⟩ := sc'.isOver
  obtain ⟨v, hv⟩ := (scu.unit.mul uα).exists_right_inv
  have oU : (lu * μ).IsOver := (or α).isOver
  have oV : v.IsOver := oU.of_mul_eq_one hv
  have oP : (l' * 𝒯.E.spec φ μ).IsOver := by rw [hmu]; exact (or' α).isOver
  have oSV : (𝒯.E.spec φ v).IsOver := Edge.isOver_map φ (Edge.isHom_id 𝒯.E) oV
  have oSX : (𝒯.E.spec φ (lu * θ)).IsOver := Edge.isOver_map φ (Edge.isHom_id 𝒯.E) ovu
  have split : l' * 𝒯.E.spec φ θ = l' * 𝒯.E.spec φ μ * 𝒯.E.spec φ v * 𝒯.E.spec φ (lu * θ) := by
    calc l' * 𝒯.E.spec φ θ = l' * 𝒯.E.spec φ θ * 𝒯.E.spec φ (lu * μ * v) := by rw [hv, map_one, mul_one]
      _ = _ := by simp only [map_mul]; ring
  have fl := Torus.far_le (𝔈 := 𝔈) (𝒯 := 𝒯) (C := C) hb1m
  have fl' := Torus.far_le (𝔈 := 𝔈) (𝒯 := 𝒯) (C := C) hb'
  have fn := Torus.far_near (𝔈 := 𝔈) (𝒯 := 𝒯) (t := t) (C := C) (m := m)
  filter_upwards [ev', fl (mem_inf_of_left scu.value), fl' (mem_inf_of_left sc'.value),
    fn.eventually (Edge.val_mul 𝒯.E pι (oP.mul oSV) oSX), fn.eventually (Edge.val_mul 𝒯.E pι oP oSV),
    fn.eventually (Edge.val_spec 𝒯.E pι φ oV), fn.eventually (Edge.val_spec 𝒯.E pι φ ovu),
    fn.eventually (Edge.val_mul 𝒯.E pφ oU oV), fn.eventually (Edge.val_one 𝒯.E pφ)] with y hy e1 e2 m1 m2 s1 s2 m3 o1
  rw [hy, split, m1, m2, s1, s2]
  have k2 := e2.2 α
  rw [htn, ← hmu, e1.2 α] at k2
  have k3 : c' y.1 * 𝒯.E.val ι (l' * 𝒯.E.spec φ μ) y.2 = (algebraMap ℂ_[p] C.C ∘ cu) y.1 * 𝒯.E.val (ι.comp φ) (lu * μ) y.2 := k2.symm
  have eq2 : 𝒯.E.val (ι.comp φ) (lu * μ) y.2 * 𝒯.E.val (ι.comp φ) v y.2 = 1 := by rw [← m3, hv, o1]
  simp only [smul_eq_mul, RingHom.comp_apply, Function.comp_apply] at k3 ⊢
  linear_combination (g' y.2 * ((y.2 (𝒯.S.π ArtinSoluble.L.Blk.primeUnit₂) : C.C) ^ N * ι (φ ω)) ^ (y.1.n / 2) *
      𝒯.E.val (ι.comp φ) v y.2 * 𝒯.E.val (ι.comp φ) (lu * θ) y.2) * k3 +
    (g' y.2 * ((y.2 (𝒯.S.π ArtinSoluble.L.Blk.primeUnit₂) : C.C) ^ N * ι (φ ω)) ^ (y.1.n / 2) *
      (algebraMap ℂ_[p] C.C (cu y.1)) * 𝒯.E.val (ι.comp φ) (lu * θ) y.2) * eq2

end ArtinAllFieldsProofs.OverconvergentValueMap
