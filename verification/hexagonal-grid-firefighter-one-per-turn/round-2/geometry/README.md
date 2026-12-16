# The first slowdown on the honeycomb

These arguments are for mathematical review. The new results in this directory are separate from the finite cutoff proofs. Their purpose is to restrict the first time three or fewer of the six directions advance. Eliminating that first slowdown would force unbounded growth.

## Which case is left?

By the [projection argument](../../geometry/projection.md), the first such turn $t$ has three consecutive stalls $A,B,C$ and three consecutive advances $D,E,F$, in cyclic order. At least one outer direction $D$ or $F$ has stalled previously. Put $s<t$ equal to the last earlier stall time among $D,E,F$. The [slack](../../geometry/front-slack.md) $R$ counts accumulated excess in the projection inequality. A nonzero increment can arise, for example, when an expanding row has a gap or a guard becomes exposed outside the six forward images.

The new deductions run as follows.

1. The [chronology proof](chronology.md) excludes a latest stall of the middle direction $E$, including ties. Reflect to put the latest stall at $F$. If $z_J$ is the first stall of $J$ strictly after $s$, then $z_A>\max(z_B,z_C)$. This also excludes a latest tie between $D$ and $F$.
2. The [spacing proof](spacing.md) forces at least six consecutive advances of $C$ spanning the first stall of $A$. The [minimum proof](minimum.md) raises the lower bound on $M=H(s)-4s+2s-C_s-F_s$ to four. The [occupied widths](widths.md) and the [equality case](eighth.md) give $t-s\ge9$.
3. The [outer restart proof](outer.md) locates a source on the restarted row away from the $A,F$ corner. When slack is unchanged through the next three turns, only descendants of the $E,F$ corner can remain on that row after the first step.
4. The [delayed row](lagged-rows.md) and [endpoint](delayed-corner.md) arguments account for sites threatened behind an advancing direction. These steps use deadline normalization where indicated. The [stationary middle case](flat-case.md) uses a first drop of the row endpoint to handle both orientations without a normalization assumption.

**For any play, if the stalled middle direction has remained at its minimum height, then $R(t)\ge1$.** This rules out zero slack at that minimum even if both outer directions had stalled previously. The minimum is one for a negative direction and zero for a positive direction. A first slowdown can still have a higher middle height or positive slack. The next question is how much slack the earlier restarts force, compared with the maximum compatible with the final three advancing rows.

Here and in the companion notes, a stall means the maximum stays fixed on that turn. Several consecutive stalls are possible. A restart is the first subsequent advance. The phrase “last restart” refers to the last such return to activity among $D,E,F$ before or at $t$, whose preceding stall is at $s$.
