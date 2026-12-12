module
public import Mathlib.Data.Nat.Log

@[expose] public section
/-! Explicit bounds for the abelian constant-power theorem. All use
integer arithmetic. The logarithm is rounded up. -/
namespace BGT.CP

def blocks (k : ℕ) := 40 + Nat.clog 2 k
def width (m : ℕ) := 10000000000 * m
def samples (k : ℕ) := blocks k * width (blocks k)
def shrink (k : ℕ) := 2*k^samples k
def depth (k : ℕ) := 1 + (5 + samples k) * Nat.clog 2 k
def coords (k : ℕ) := 16 * depth k
def radiusInv (k : ℕ) := 20 * (coords k + 1)

def lane (k M : ℕ) := (256*k*M)^2
def expense (k m M : ℕ) := 2*(k*2^m)^(m*lane k M)*2^m

def Flat.scaleDenom (n : ℕ) := 2^(128*(2*(5*n)+1))*10000000000^(2*(5*n))
def gain (n M : ℕ) := 10*3^n*M
def bins (n M : ℕ) := gain n M * Flat.scaleDenom n
def binCount (n M : ℕ) := (2*4*bins n M+1)^n

/-- At most cubic in log(2k). -/
def rankBound (k : ℕ) := 10 * coords k

/-- Its binary logarithm is O(k² log¹²(2k)). -/
def loss (k : ℕ) := expense k (depth k) (2*radiusInv k) * binCount (coords k) (radiusInv k)

end BGT.CP
