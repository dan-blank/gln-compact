import GaussianModel.AllRanks.CuspForms.Operations
import GaussianModel.Ramanujan.Automorphic.Spectrum.CongruenceSubgroups
import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Defs
import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Statement.AdelicHypotheses
import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.AdelicGroup
import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Haar
import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Smooth

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Close.Spectrum
open NumberField AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic AutomorphicGLn.Family MeasureTheory Topology Filter
open RamanujanBound.Cusp (GA)

variable {k : Type} [Field k] [NumberField k] [quadratic : IsImaginaryQuadratic k] {n : ℕ}

open InfinitePlace InfinitePlace.Completion in
variable (k) in
theorem exists_complex : ∃ e : InfiniteAdeleRing k ≃+* ℂ, Continuous e ∧ Continuous e.symm ∧ ∀ a, e (algebraMap k _ a) = emb k a := by
  have := quadratic.complex
  have : Subsingleton (InfinitePlace k) := Fintype.card_le_one_iff_subsingleton.1 <| by
    have := (IsTotallyComplex.finrank k).symm.trans quadratic.degree
    rw [card_eq_nrRealPlaces_add_nrComplexPlaces, IsTotallyComplex.nrRealPlaces_eq_zero]; omega
  let _ := uniqueOfSubsingleton (InfinitePlace.mk (emb k))
  have c := IsTotallyComplex.isComplex (default : InfinitePlace k)
  let e : InfiniteAdeleRing k ≃+* ℂ := (RingEquiv.piUnique fun w : InfinitePlace k => w.Completion).trans (ringEquivComplexOfIsComplex c)
  let h : InfiniteAdeleRing k ≃ₜ ℂ := (Homeomorph.piUnique fun w : InfinitePlace k => w.Completion).trans (isometryEquivComplexOfIsComplex c).toHomeomorph
  have value (a) : e (algebraMap k _ a) = (InfinitePlace.mk (emb k)).embedding a := extensionEmbedding_coe _ _
  obtain same | same := embedding_mk_eq (emb k)
  · exact ⟨e, h.continuous, h.symm.continuous, same ▸ value⟩
  · exact ⟨e.trans starRingAut, continuous_star.comp h.continuous, h.symm.continuous.comp continuous_star, fun a => by simp [value, same]⟩

variable (k) in
def adeles : GaussianFoundations.Ideles.Adele k ≃+* Adele k := RingEquiv.prodCongr (exists_complex k).choose (.refl _)

theorem continuous_adeles : Continuous (adeles k) := (exists_complex k).choose_spec.1.prodMap continuous_id
theorem continuous_adeles_symm : Continuous (adeles k).symm := (exists_complex k).choose_spec.2.1.prodMap continuous_id
theorem adeles_fst {x} : (adeles k x).1 = 0 ↔ GaussianFoundations.Ideles.arch x = 0 :=
  (exists_complex k).choose.map_eq_zero_iff.trans (InfiniteAdeleRing.ringEquiv_mixedSpace k).map_eq_zero_iff.symm

def toG : GA n k →* G k n := Matrix.GeneralLinearGroup.map (adeles k).toRingHom
def ofG : G k n →* GA n k := Matrix.GeneralLinearGroup.map (adeles k).symm.toRingHom

theorem toG_apply (g : GA n k) (i j) : toG g i j = adeles k (g i j) := rfl
@[simp] theorem toG_ofG (g : G k n) : toG (ofG g) = g := Units.ext (Matrix.ext fun _ _ => (adeles k).apply_symm_apply _)
@[simp] theorem ofG_toG (g : GA n k) : ofG (toG g) = g := Units.ext (Matrix.ext fun _ _ => (adeles k).symm_apply_apply _)
@[fun_prop] theorem continuous_toG : Continuous (toG : GA n k → _) := .units_map _ (continuous_id.matrix_map continuous_adeles)
@[fun_prop] theorem continuous_ofG : Continuous (ofG : G k n → _) := .units_map _ (continuous_id.matrix_map continuous_adeles_symm)
@[simp] theorem locPart_toG (v) (g : GA n k) : locPart v (toG g) = RamanujanBound.Cusp.comp v g := Units.ext rfl

theorem toG_sub_one (g : GA n k) (i j) : ((toG g).1 - 1) i j = adeles k ((g.1 - 1) i j) := by
  simp [toG_apply, Matrix.one_apply]

theorem infPart_toG {g : GA n k} : infPart (toG g) = 1 ↔ RamanujanBound.Cusp.compArch g = 1 := by
  rw [RamanujanBound.Cusp.Spectrum.compArch_eq_one, ← infPart.map_one (M := G k n), ← agree_none_iff]
  exact forall₂_congr fun i j => by rw [← adeles_fst, ← toG_sub_one]; exact sub_eq_zero.symm

end FormsAsCovers.Close.Spectrum
