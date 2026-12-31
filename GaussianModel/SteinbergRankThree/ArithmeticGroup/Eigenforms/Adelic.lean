import GaussianModel.SteinbergRankThree.ArithmeticGroup.Eigenforms.Twist
import GaussianModel.SteinbergRankThree.ArithmeticGroup.FullAdeles

noncomputable section

namespace SteinbergRankThree.Forms

open NumberField GaussianFoundations.Ideles Filter Topology Matrix
open Statement hiding adeleAt

variable [Datum]

structure Product where
  ψ : ℚ_[ℓ] ≃+* lam.adicCompletion E
  iso (x) : ‖ψ x‖ = ‖x‖
  J : Adeles E D ≃+* Addr × M3 ℚ_[ℓ]
  continuous : Continuous J.symm
  of (d) : J (Adeles.of E D d) = (addr d, matL d)
  scalar (r : Adele E) : J (algebraMap _ _ r) = (algebraMap _ _ (Away.proj lam r), scalar _ (ψ.symm (ev lam r)))

def product : Product := ⟨equivL.symm, norm_completionEquiv_symm _ _, Full.equiv, Full.continuous_symm,
  fun d => Prod.ext (Full.addr_of d) (Full.mat_of d), fun r => Prod.ext (Full.addr_algebraMap r) (Full.mat_algebraMap r)⟩

end SteinbergRankThree.Forms
