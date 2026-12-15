# Strict aligned profile exclusion

An actual aligned open-3N window with 14 distinct labels, the scale N among
the labels, and at most 13 marks can have only strict-strip profile (3,5,3).
Profile (2,7,2) is impossible for any positive N and any aligned origin.

For the minimum strict left point u, an occupied first-cut slot (u,y)
forces 2y-u into the window whenever it can reflect to the right, apart
from its symmetric anchor. The potentially dangerous outward asymmetric
slot would force a smaller left point, contradicting the choice of u.

For an occupied second-cut slot (t,z), if 2t-z lies beyond the left
endpoint there are only two possible rank-exception graphs. The
asymmetric overshoot cannot touch the maximum right point. Otherwise
u <= 2t-z, including when the predecessor is the first cut itself.
Reflect the middle suffix above t along this fixed row, charging the
omitted first-cut cells and at most one symmetric anchor.

Result: at most Ferrers(m,r,l*m-s+1) + r + (r-1) slots for s labels
below N. For (2,7,2) with s=13 this is 7+2+1=10, a contradiction.
No finite coordinate cap or conjectural hypothesis. The aligned (3,5,3)
case and the overall fourteen-label theorem remain open here.
