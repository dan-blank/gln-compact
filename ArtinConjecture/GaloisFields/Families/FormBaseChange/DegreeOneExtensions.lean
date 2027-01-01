import Reciprocity.RegularWeight.PadicGroups.LocalLanglands.Statement
set_option autoImplicit false
open Matrix LocalCorrespondence LocalCorrespondence.LF
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.F8f_blk
variable {x y : LocalCorrespondence.LF} {n : ℕ}

theorem localNorm_embedding_of_deg_one (e : LocalCorrespondence.Ext x y) (hd : e.deg = 1) (z : x.K) : e.nm (e.f z) = z := by
  letI := e.f.toAlgebra
  have h : Module.finrank x.K y.K = 1 := hd
  show Algebra.norm x.K (algebraMap x.K y.K z) = z
  rw [Algebra.norm_algebraMap, h, pow_one]

theorem f_surj (e : LocalCorrespondence.Ext x y) (hd : e.deg = 1) : Function.Surjective e.f := fun z => by
  letI := e.f.toAlgebra
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (1 : y.K) one_ne_zero).1 hd z
  exact ⟨c, by rw [← hc, Algebra.smul_def, mul_one]; rfl⟩

theorem embedding_localNorm_of_deg_one (e : LocalCorrespondence.Ext x y) (hd : e.deg = 1) (z : y.K) : e.f (e.nm z) = z := by
  obtain ⟨c, rfl⟩ := f_surj e hd z
  rw [localNorm_embedding_of_deg_one e hd]

end ArtinGaloisProofs.F8f_blk
