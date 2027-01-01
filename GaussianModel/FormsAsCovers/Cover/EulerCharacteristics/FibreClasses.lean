import GaussianModel.FormsAsCovers.Cover.EulerCharacteristics.IntersectionNumbers
import GaussianModel.FormsAsCovers.SheafTests.DivisorAlgebra.IntersectionNumbers
import GaussianModel.FormsAsCovers.Cover.Base.Main
import GaussianModel.FormsAsCovers.ShtukaSquare.LineHeights.SmallLineHeights

noncomputable section

namespace FormsAsCovers.Cover.Thick
open GaussianFoundations GaussianFoundations.Integers Grand Grand.Limit FormsAsCovers.Graph FormsAsCovers.Period FormsAsCovers.Close GraphMeasures Filter Topology NumberField Real

variable {L L' : Lin} [World L] [Arith L] [World L'] [GaussianFoundations.Sheaves L'] [GaussianFoundations.Places L'] {Z : GaussianFoundations.Flow} {N : Integers.Cover (thetaCode L) Z} {R : Realisation N L'}
  {n d : ℕ} [HasField n] [NeZero n] [IsGauss (Fld n)] [IsPrincipalIdealRing (𝓞 (Fld n))] {Γ : LanglandsGroupTheory.Labels N (Fld n)} {P : Type} [Meets d P]
  {E : (ℕ →₀ ℝ) →ₗ[ℝ] Triple L' Z} {x : P → Pair n × (ℕ → ℝ)} {A : Set (Fibre R (base n))} {𝒯 : AddSubmonoid (flow Γ → ℝ)}
  {D : Period.Base ((boxes (n := base n) R Γ).only A) (total P) 𝒯}

omit [IsPrincipalIdealRing (𝓞 (Fld n))] in
theorem poles_two {m : ℕ} [HasField m] {c : Chain m} (f : c.IsFixed) : max (-c.fieldAnomaly (JointVariety.two m)) 0 = log 2 * c.z := by
  have two : (JointVariety.two m).1 = (2 : ℕ) := by simp [JointVariety.two]
  obtain z | z := c.z_nonneg.eq_or_lt
  · rw [f.fieldAnomaly_of_sharp z.symm, ← z, neg_neg, mul_zero, two]
    exact max_eq_right (mul_nonpos_of_nonneg_of_nonpos (c.zFin_nonneg _) (log_nonpos (by positivity) (by simpa only [map_natCast, FinitePlace.mk_apply] using FinitePlace.norm_le_one (Fld m) c.prime (2 : ℕ))))
  · rw [f.fieldAnomaly_of_z_pos z, two, InfinitePlace.map_natCast, neg_neg, mul_comm]; exact max_eq_left (by positivity)

theorem exists_pos {Q : Type} [Meets (2 * frank n - 1) Q] {x : Q → _} {𝓖 𝓗 𝓒 f S} {J : Over.Total (L := L) (n := n) 𝓖 𝓗 𝓒 f} (r : Over.Realises x J.numbers S) :
    ∃ g : Q → ℝ, IsConvex g ∧ 0 < Meets.deg (cl (fun p => (x p).1.det.z) * cl (fun p => (x p).1.det.mirror.z) * cl g ^ (2 * frank n - 1 - 1)) := by
  obtain ⟨Δ, poly, -, pos⟩ := Blur.Lines.exists_pos 𝓖 (m := 2 * frank n - 1 - 1) (by have := NeZero.pos (frank n); omega)
  obtain ⟨c, c0, eq⟩ := J.restrict
  let e := -(AddMonoidHom.inl (Joint n) (ℕ →₀ ℝ)).comp (.inl ..)
  let F := Fin.cons (α := fun _ => _) (Toric.seg (anomalyExponent (JointVariety.two n))) (Fin.cons (Toric.seg (anomalyExponent (JointVariety.two n)).exponentFieldMirror) fun _ : Fin (2 * frank n - 1 - 1) => Δ)
  have shape : ∀ i, IsPolytope (F i) := Fin.cases (Toric.isPolytope_seg _) (Fin.cases (Toric.isPolytope_seg _) fun _ => poly)
  have key := r.computes fun i => ((shape i).comp e).toric
  simp only [← Chow.map_of e (shape _).toric, ← map_prod] at key
  replace key := (mul_pos c0 pos).trans_eq (.trans (by simp [F, Fin.prod_univ_succ]) (key.trans (DFunLike.congr_fun eq _)).symm)
  have a (p) : Toric.seg (anomalyExponent (JointVariety.two n)) ((Over.val (x p)).comp e) = log 2 * (x p).1.det.z := by
    rw [← poles_two (r.dets.fixed p)]; erw [(x p).1.first (JointVariety.two n)]; rw [← val_anomalyExponent]; simp [Toric.seg, e, Over.val, Pair.val]
  have b (p) : Toric.seg (anomalyExponent (JointVariety.two n)).exponentFieldMirror ((Over.val (x p)).comp e) = log 2 * (x p).1.det.mirror.z := by
    rw [← Chain.fieldMirror_z, ← poles_two (r.dets.fixed p).isFixed_fieldMirror]; erw [(x p).1.second (JointVariety.two n)]
    rw [← val_fmirror_anomalyExponent]; simp [Toric.seg, e, Over.val, Pair.val]
  refine ⟨fun p => Δ ((Over.val (x p)).comp e), ?_, by simpa [F, Fin.prod_univ_succ, a, b, cl_mul, mul_assoc, log_pos] using key⟩
  obtain ⟨s, h, rfl⟩ := poly
  exact .sup' h (f := fun φ p => Over.val (x p) (e φ)) fun φ _ => .of_unit ((r.mem_units _).2 ⟨_, rfl⟩)

end FormsAsCovers.Cover.Thick
