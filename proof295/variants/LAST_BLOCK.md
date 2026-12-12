# The clock after a long final block of pairs

## General result

Consider an ordinary trajectory of the [common six-state machine](../RAW.md) or a reflected and relabelled start of it. Suppose a literal prefix of \(t_0\) transitions reaches an encoded queue of sum \(u_0\). From then on use the [ordinary row clock](../../teams/G/CLOCK.md) through the first gate, including the final write of one. This statement concerns **any** such trajectory meeting the bounds below. Its two concrete applications are proved in [the 125 and 295 calculation](COMMON_RATIO.md).

Use \(T\) for the total number of raw steps and \(N\) for the final number of ones. Write \(X,\ell\) for the live queue sum and length just before the terminal test at level \(n\). Let \(F_0=0,F_1=1\), \(B_j=F_{j+3}-2\) and
\[
 a=B_{n-1},\quad b=B_n,\quad c=B_{n-2}=b-a-2,\quad
 Z=N-16X=\ell-3b+a+n+(n\bmod2)+21 .
\]
The last equality is the [gate score formula](../../teams/G/SIZE.md). Assume the trajectory ends with \(k\) ordinary pairs at level \(n-1\), then a single up and the terminal test. There may have been more pairs immediately before these \(k\).

Let \(M\) be any positive integer satisfying all of the following.

* \(M\ge 2^{64}\), \(1\le u_0<M\), \(0\le t_0<M\), and \(k>9\log_2 M\).
* The number of ordinary rows, including the gate, is below \(M\). Throughout these rows the register, neighboring Fibonacci cutoffs used by the clock, tested or taken fronts, and lengths of the live queues are below \(M\). Each adjacent climb duration is at most \(4096M^3\).
* All ordinary row sums are nondecreasing until the gate. At every complete row the new sum is \(dq+\delta\), where \(q\) is the old sum, \(d\) is 2, 8 or 64 for the corresponding row, and \(|\delta|\le 2^{18}M\). At the gate \(|Z|<M\).

These elementary bounds allow considerable slack. For example, monotonicity follows directly from appending positive entries, since a take replaces its front by an entry at least as large. The bound on \(\delta\) follows by composing at most four individual output updates as in [the quadratic estimate](../../teams/G/COST.md). The hypotheses require no polynomial upper bound on \(X\) in terms of \(M\).

Introduce the integer
\[
                 J=56000a+204400b+135838 .
\]
Then the exact time has the following second-order estimate.
\[
 \boxed{\quad \left|\frac{6T}{N}
           -\left(25N-50Z-\frac{J}{392}\right)\right|
                            <\frac{2^{-k}}{392} .\quad}              \tag{1}
\]
It follows in particular that
\[
 T<\frac{25}{6}N^2,\qquad
 \left\lfloor\frac{6T}{N}\right\rfloor
             =25N-50Z-\left\lceil\frac{J}{392}\right\rceil .
\]
Indeed \(19600Z+J=75600a+145600b+19600(\ell+n+(n\bmod2)+21)+135838>0\), while \(J\equiv6\bmod8\) excludes integrality.

There is a stronger digit statement. Put \(r=392-(J\bmod392)\), with the remainder in \([0,392)\). Then \(r\equiv2\bmod8\) and \(r\equiv4\bmod7\). For every \(0\le j\le k\), the distance from \(2^jr/392\) to an integer is at least \(1/392\). Thus (1) fixes the first \(k\) fractional binary digits of \(6T/N\) to those of \(r/392\). This rational has reduced denominator \(196=4\cdot49\). Its binary expansion has two introductory digits and a repeating block of exactly 21 digits. In fact \(2^3=1+7\), so \(2^{3t}\equiv1+7t\bmod49\) and the order modulo 49 is 21. The statement concerns this long finite prefix. It leaves the later digits open.

## 1. Cancel the leading squares

Use the exact [row clock](../../teams/G/CLOCK.md), whose [polynomial table](../../teams/G/clock_check.py) uses newest-first moment \(m\). For each completed row of duration \(D\), changing sum \(q\) to \(q'\), assign the residual
\[
                            R=3D-50(q'^2-q^2).
\]
Use \(R=3D-3150X^2\) at the terminal row. The residuals together with the startup contribution \(3t_0-50u_0^2\) sum to \(3T-3200X^2\).

In the calculations below, any row remainder independent of the current \(q,m\) is below \(M^4\) in absolute value. This follows directly from the seven polynomials. They contain at most 32 terms, with coefficients of absolute value below \(10^5\), and products of degree at most two outside the separate climb durations. The subtracted affine squares have constant offset of absolute value below \(2^{18}M\) by the [clock estimate](../../teams/G/COST.md).

Let \(q_0\) denote the live sum at the beginning of the final \(k\) pairs, local to this argument. The entire residual accumulated before that block, including startup, has absolute value below \(M^4(q_0+M)\). To see this, follow section 3 of the quadratic estimate, stopping at the start of the block. Every earlier sum is at most \(q_0\), and the moment is at most \(Mq_0\). For one row with new sum \(dq+\delta\), the coefficient of \(q^2\) in its duration is \(50(d^2-1)/3\). This cancels in \(R\). Every other monomial in the duration is bounded by \(4096M^2(q_0+M)\) before its integer coefficient. Subtracting the additional terms \(100dq\delta+50\delta^2\) therefore leaves a total bounded by \(2^{45}M^2(q_0+M)\) per row. Fewer than \(M\) rows and the startup correction, of absolute value below \(53M^2\), give the stated prefix bound.

For each of the final pairs the current level is \(n-1\), the cutoffs in the clock are \(c,a\), and
\[
 \begin{split}
 \delta &= c+2a+3x-4,\quad q'=8q+\delta,\quad
                    m'=m+5q+a+x-3,\\
 R&=(400c+200a+300x+3665)q+396m+\varepsilon,
                        \qquad |\varepsilon|<M^4.
 \end{split}
\]
For example, the linear coefficient comes from
\(3(400c+600a+900x+155)-800\delta\). At each pair the change of \(m-5q/7\) is \(a+x-3-5\delta/7\), of absolute value below \(12M\). Initially \(0\le m\le Mq_0\). Hence throughout the block, including its end,
\[
                    |m-5q/7|< Mq_0+12M^2 .                        \tag{2}
\]

## 2. Sum backwards from the last level increase

Write \(q_u,m_u\) for the sum and moment just before that increase. The register there is \(a+2\) because the terminal test has register 1. Number the pairs backwards by \(t=0,\ldots,k-1\). The pair register is \(x=a-2t\). Its input sum differs from \(q_u8^{-t-1}\) by less than \(2M\), by summing \(\delta\) backwards with \(|\delta|<7M\). Using (2) gives the combined residual of the block as
\[
 \begin{split}
  &q_u\sum_{t\ge0}8^{-t-1}\big(400c+500a-600t+3665+1980/7\big)
                    +\varepsilon_1\\
  &\hspace{25pt}
       =q_u\left(\frac{400c+500a}{7}+\frac{27035}{49}\right)
                    +\varepsilon_1 ,
           \qquad |\varepsilon_1|<M^6(q_0+M).
 \end{split}
\]
The series use \(\sum 8^{-t-1}=1/7\) and \(\sum t8^{-t-1}=1/49\). Each finite term incurs error at most \(M^4+396(Mq_0+12M^2)+2^{15}M^2\). There are fewer than \(M\) terms. The omitted tail is bounded by \(2^{16}Mq_u8^{-k}<2^{16}M(q_0+2M)\). These bounds fit the stated allowance.

The last increase gives \(X=2q_u+a+1\) and the terminal moment \(m_u+q_u\). For this increase and the terminal row the two residuals are
\[
 \begin{split}
 R_u&=(100a+571)q_u+132m_u+\varepsilon_u,\\
 R_g&=(-1200a-4200b-3663)X+396(m_u+q_u)+\varepsilon_g,
                  \qquad |\varepsilon_u|,|\varepsilon_g|<M^4 .
 \end{split}
\]
Use (2) again, replace \(q_u\) by \(X/2-(a+1)/2\), and add. The coefficient of \(X\) in the sum is
\[
 -1200a-4200b-3663+
 \tfrac12\left(
 \frac{400c+500a}{7}+\frac{27035}{49}+100a+571+\frac{5412}{7}
          \right)=-J/49 .
\]
The remaining terms, including the prefix and the two replacements, have total absolute value below \(M^7(q_0+M)\). After multiplying by 49,
\[
                |147T-156800X^2+JX|<M^8(q_0+M)<2^{-2k}X .
\]
For the last inequality \(\delta>0\) on the final pairs, so \(X>2\cdot8^kq_0\). Also \(M^9<2^k\) by assumption, and \(q_0+M\le2Mq_0\).

Substituting \(N=16X+Z\), the exact identity
\[
 2352T-N(9800N-19600Z-J)
             =16(147T-156800X^2+JX)+9800Z^2+JZ
\]
proves (1). Indeed \(|Z|<M,\ 0<J<2^{19}M,\ N>15X\) and \(X>2\cdot8^k\). The right side therefore has absolute value below \(N2^{-k}\).

## 3. Arithmetic checks

From the directory containing this note run **python3 -B phase135/second.py**. The [test](phase135/second.py) evaluates the exact row clock on 351 artificial final blocks, from levels 17 through 55, with three pair counts and three initial queue scales. It checks the residuals, the integer quotient and its sign on each. These examples test the coefficients without assuming any large-number endpoint calculation. The proof above supplies the general statement.

For any specific endpoint, \(J\bmod392\) depends only on \(n\bmod16\). Indeed both Fibonacci coefficients are multiples of 56 and \(F_{16},F_{17}\equiv0,1\bmod7\). Thus even the huge finite fractional expansion in the theorem uses just a small residue of the terminal level.
