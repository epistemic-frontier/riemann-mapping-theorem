${
  $d n F $.
  $d n M $.
  rmgoursatstep.1 $e |- ( ph -> ( F : NN --> ( ( ( RR X. RR ) X. RR+ ) i^i W )
    /\ A. n e. NN ( ( 2nd ` ( F ` ( n + 1 ) ) ) = ( ( 2nd ` ( F ` n ) ) / 2 )
    /\ ( ( 1st ` ( 1st ` ( F ` n ) ) ) <_ ( 1st ` ( 1st ` ( F ` ( n + 1 ) ) )
    ) /\ ( ( 1st ` ( 1st ` ( F ` ( n + 1 ) ) ) ) + ( 2nd ` ( F ` ( n + 1 ) ) )
    ) <_ ( ( 1st ` ( 1st ` ( F ` n ) ) ) + ( 2nd ` ( F ` n ) ) ) ) /\ ( ( 2nd
    ` ( 1st ` ( F ` n ) ) ) <_ ( 2nd ` ( 1st ` ( F ` ( n + 1 ) ) ) ) /\ ( (
    2nd ` ( 1st ` ( F ` ( n + 1 ) ) ) ) + ( 2nd ` ( F ` ( n + 1 ) ) ) ) <_ ( (
    2nd ` ( 1st ` ( F ` n ) ) ) + ( 2nd ` ( F ` n ) ) ) ) ) ) ) $.
  rmgoursatstep.2 $e |- ( ph -> M e. NN ) $.
  $( Specialize the nested-square recursion at an arbitrary positive index. $)
  rmgoursatstep $p |- ( ph -> ( ( 2nd ` ( F ` ( M + 1 ) ) ) = ( ( 2nd ` ( F `
    M ) ) / 2 ) /\ ( ( 1st ` ( 1st ` ( F ` M ) ) ) <_ ( 1st ` ( 1st ` ( F ` (
    M + 1 ) ) ) ) /\ ( ( 1st ` ( 1st ` ( F ` ( M + 1 ) ) ) ) + ( 2nd ` ( F ` (
    M + 1 ) ) ) ) <_ ( ( 1st ` ( 1st ` ( F ` M ) ) ) + ( 2nd ` ( F ` M ) ) ) )
    /\ ( ( 2nd ` ( 1st ` ( F ` M ) ) ) <_ ( 2nd ` ( 1st ` ( F ` ( M + 1 ) ) )
    ) /\ ( ( 2nd ` ( 1st ` ( F ` ( M + 1 ) ) ) ) + ( 2nd ` ( F ` ( M + 1 ) ) )
    ) <_ ( ( 2nd ` ( 1st ` ( F ` M ) ) ) + ( 2nd ` ( F ` M ) ) ) ) ) ) $=
    wph vn cv c1 caddc co cF cfv c2nd cfv vn cv cF cfv c2nd cfv c2 cdiv co
      wceq vn cv cF cfv c1st cfv c1st cfv vn cv c1 caddc co cF cfv c1st cfv
      c1st cfv cle wbr vn cv c1 caddc co cF cfv c1st cfv c1st cfv vn cv c1
      caddc co cF cfv c2nd cfv caddc co vn cv cF cfv c1st cfv c1st cfv vn cv
      cF cfv c2nd cfv caddc co cle wbr wa vn cv cF cfv c1st cfv c2nd cfv vn cv
      c1 caddc co cF cfv c1st cfv c2nd cfv cle wbr vn cv c1 caddc co cF cfv
      c1st cfv c2nd cfv vn cv c1 caddc co cF cfv c2nd cfv caddc co vn cv cF
      cfv c1st cfv c2nd cfv vn cv cF cfv c2nd cfv caddc co cle wbr wa w3a cM
      c1 caddc co cF cfv c2nd cfv cM cF cfv c2nd cfv c2 cdiv co wceq cM cF cfv
      c1st cfv c1st cfv cM c1 caddc co cF cfv c1st cfv c1st cfv cle wbr cM c1
      caddc co cF cfv c1st cfv c1st cfv cM c1 caddc co cF cfv c2nd cfv caddc
      co cM cF cfv c1st cfv c1st cfv cM cF cfv c2nd cfv caddc co cle wbr wa cM
      cF cfv c1st cfv c2nd cfv cM c1 caddc co cF cfv c1st cfv c2nd cfv cle wbr
      cM c1 caddc co cF cfv c1st cfv c2nd cfv cM c1 caddc co cF cfv c2nd cfv
      caddc co cM cF cfv c1st cfv c2nd cfv cM cF cfv c2nd cfv caddc co cle wbr
      wa w3a vn cn cM vn cM vn cv c1 caddc co cF cfv vn cv cF cfv cM c1 caddc
      co cF cfv cM cF cfv vn cv cM wceq vn cv c1 caddc co cM c1 caddc co cF vn
      cv cM wceq vn cv cM c1 caddc vn cv cM wceq id oveq1d fveq2d vn cv cM
      wceq vn cv cF cfv cM cF cfv c2nd vn cM cF rmfsx038 fveq2d vn cv cM wceq
      vn cv cF cfv c1st cfv cM cF cfv c1st cfv c1st vn cv cM wceq vn cv cF cfv
      cM cF cfv c1st vn cM cF rmfsx038 fveq2d fveq2d vn cv cM wceq vn cv c1
      caddc co cF cfv c1st cfv cM c1 caddc co cF cfv c1st cfv c1st vn cv cM
      wceq vn cv c1 caddc co cF cfv cM c1 caddc co cF cfv c1st vn cv cM wceq
      vn cv c1 caddc co cM c1 caddc co cF vn cv cM wceq vn cv cM c1 caddc vn
      cv cM wceq id oveq1d fveq2d fveq2d fveq2d vn cv cM wceq vn cv c1 caddc
      co cF cfv c1st cfv c1st cfv cM c1 caddc co cF cfv c1st cfv c1st cfv vn
      cv c1 caddc co cF cfv c2nd cfv cM c1 caddc co cF cfv c2nd cfv caddc vn
      cv cM wceq vn cv c1 caddc co cF cfv c1st cfv cM c1 caddc co cF cfv c1st
      cfv c1st vn cv cM wceq vn cv c1 caddc co cF cfv cM c1 caddc co cF cfv
      c1st vn cv cM wceq vn cv c1 caddc co cM c1 caddc co cF vn cv cM wceq vn
      cv cM c1 caddc vn cv cM wceq id oveq1d fveq2d fveq2d fveq2d vn cv cM
      wceq vn cv c1 caddc co cF cfv cM c1 caddc co cF cfv c2nd vn cv cM wceq
      vn cv c1 caddc co cM c1 caddc co cF vn cv cM wceq vn cv cM c1 caddc vn
      cv cM wceq id oveq1d fveq2d fveq2d oveq12d vn cv cM wceq vn cv cF cfv
      c1st cfv c1st cfv cM cF cfv c1st cfv c1st cfv vn cv cF cfv c2nd cfv cM
      cF cfv c2nd cfv caddc vn cv cM wceq vn cv cF cfv c1st cfv cM cF cfv c1st
      cfv c1st vn cv cM wceq vn cv cF cfv cM cF cfv c1st vn cM cF rmfsx038
      fveq2d fveq2d vn cv cM wceq vn cv cF cfv cM cF cfv c2nd vn cM cF
      rmfsx038 fveq2d oveq12d vn cv cM wceq vn cv cF cfv c1st cfv cM cF cfv
      c1st cfv c2nd vn cv cM wceq vn cv cF cfv cM cF cfv c1st vn cM cF
      rmfsx038 fveq2d fveq2d vn cv cM wceq vn cv c1 caddc co cF cfv c1st cfv
      cM c1 caddc co cF cfv c1st cfv c2nd vn cv cM wceq vn cv c1 caddc co cF
      cfv cM c1 caddc co cF cfv c1st vn cv cM wceq vn cv c1 caddc co cM c1
      caddc co cF vn cv cM wceq vn cv cM c1 caddc vn cv cM wceq id oveq1d
      fveq2d fveq2d fveq2d vn cv cM wceq vn cv c1 caddc co cF cfv c1st cfv
      c2nd cfv cM c1 caddc co cF cfv c1st cfv c2nd cfv vn cv c1 caddc co cF
      cfv c2nd cfv cM c1 caddc co cF cfv c2nd cfv caddc vn cv cM wceq vn cv c1
      caddc co cF cfv c1st cfv cM c1 caddc co cF cfv c1st cfv c2nd vn cv cM
      wceq vn cv c1 caddc co cF cfv cM c1 caddc co cF cfv c1st vn cv cM wceq
      vn cv c1 caddc co cM c1 caddc co cF vn cv cM wceq vn cv cM c1 caddc vn
      cv cM wceq id oveq1d fveq2d fveq2d fveq2d vn cv cM wceq vn cv c1 caddc
      co cF cfv cM c1 caddc co cF cfv c2nd vn cv cM wceq vn cv c1 caddc co cM
      c1 caddc co cF vn cv cM wceq vn cv cM c1 caddc vn cv cM wceq id oveq1d
      fveq2d fveq2d oveq12d vn cv cM wceq vn cv cF cfv c1st cfv c2nd cfv cM cF
      cfv c1st cfv c2nd cfv vn cv cF cfv c2nd cfv cM cF cfv c2nd cfv caddc vn
      cv cM wceq vn cv cF cfv c1st cfv cM cF cfv c1st cfv c2nd vn cv cM wceq
      vn cv cF cfv cM cF cfv c1st vn cM cF rmfsx038 fveq2d fveq2d vn cv cM
      wceq vn cv cF cfv cM cF cfv c2nd vn cM cF rmfsx038 fveq2d oveq12d
      rmcs230 wph cn cr cr cxp crp cxp cW cin cF wf vn cv c1 caddc co cF cfv
      c2nd cfv vn cv cF cfv c2nd cfv c2 cdiv co wceq vn cv cF cfv c1st cfv
      c1st cfv vn cv c1 caddc co cF cfv c1st cfv c1st cfv cle wbr vn cv c1
      caddc co cF cfv c1st cfv c1st cfv vn cv c1 caddc co cF cfv c2nd cfv
      caddc co vn cv cF cfv c1st cfv c1st cfv vn cv cF cfv c2nd cfv caddc co
      cle wbr wa vn cv cF cfv c1st cfv c2nd cfv vn cv c1 caddc co cF cfv c1st
      cfv c2nd cfv cle wbr vn cv c1 caddc co cF cfv c1st cfv c2nd cfv vn cv c1
      caddc co cF cfv c2nd cfv caddc co vn cv cF cfv c1st cfv c2nd cfv vn cv
      cF cfv c2nd cfv caddc co cle wbr wa w3a vn cn wral rmgoursatstep.1
      simprd rmgoursatstep.2 rspcdva $.
  $( All coordinate and positivity requirements hold throughout the recursion.
    $)
  rmgoursattr $p |- ( ph -> ( ( 1st ` ( 1st ` ( F ` M ) ) ) e. RR /\ ( 2nd ` (
    1st ` ( F ` M ) ) ) e. RR /\ ( 2nd ` ( F ` M ) ) e. RR+ ) ) $=
    wph cM cF cfv cW wph cn cr cr cxp crp cxp cW cin cM cF wph cn cr cr cxp
      crp cxp cW cin cF wf vn cv c1 caddc co cF cfv c2nd cfv vn cv cF cfv c2nd
      cfv c2 cdiv co wceq vn cv cF cfv c1st cfv c1st cfv vn cv c1 caddc co cF
      cfv c1st cfv c1st cfv cle wbr vn cv c1 caddc co cF cfv c1st cfv c1st cfv
      vn cv c1 caddc co cF cfv c2nd cfv caddc co vn cv cF cfv c1st cfv c1st
      cfv vn cv cF cfv c2nd cfv caddc co cle wbr wa vn cv cF cfv c1st cfv c2nd
      cfv vn cv c1 caddc co cF cfv c1st cfv c2nd cfv cle wbr vn cv c1 caddc co
      cF cfv c1st cfv c2nd cfv vn cv c1 caddc co cF cfv c2nd cfv caddc co vn
      cv cF cfv c1st cfv c2nd cfv vn cv cF cfv c2nd cfv caddc co cle wbr wa
      w3a vn cn wral rmgoursatstep.1 simpld rmgoursatstep.2 ffvelcdmd
      rmgourstype $.
$}
${
  $d .|| x $.
  $d A x $.
  $d C x $.
  $d D x $.
  rmws074.1 $e |- ( x = A -> B = D ) $.
  $( Shared derivation using fvmpt, fveq2d, fveq2d, eqid, fvex. $)
  rmws074 $p |- ( A e. NN -> ( ( x e. NN |-> ( .|| ` ( C ` B ) ) ) ` A ) = (
    .|| ` ( C ` D ) ) ) $=
    vx cA cB cC cfv c.pa cfv cD cC cfv c.pa cfv cn vx cn cB cC cfv c.pa cfv
      cmpt vx cv cA wceq cB cC cfv cD cC cfv c.pa vx cv cA wceq cB cD cC
      rmws074.1 fveq2d fveq2d vx cn cB cC cfv c.pa cfv cmpt eqid cD cC cfv
      c.pa fvex fvmpt $.
$}


${
  $d n v l k $.
  $d n F $.
  $d n E $.
  $d n W $.
  $d v F $.
  $d v E $.
  $d v W $.
  $d l F $.
  $d l E $.
  $d l W $.
  $d k F $.
  $d k E $.
  $d k W $.
  $d k ph $.
  $d l ph $.
  rmgourslength.1 $e |- ( ph -> ( F : NN --> ( ( ( RR X. RR ) X. RR+ ) i^i W )
    /\ A. n e. NN ( ( 2nd ` ( F ` ( n + 1 ) ) ) = ( ( 2nd ` ( F ` n ) ) / 2 )
    /\ ( ( 1st ` ( 1st ` ( F ` n ) ) ) <_ ( 1st ` ( 1st ` ( F ` ( n + 1 ) ) )
    ) /\ ( ( 1st ` ( 1st ` ( F ` ( n + 1 ) ) ) ) + ( 2nd ` ( F ` ( n + 1 ) ) )
    ) <_ ( ( 1st ` ( 1st ` ( F ` n ) ) ) + ( 2nd ` ( F ` n ) ) ) ) /\ ( ( 2nd
    ` ( 1st ` ( F ` n ) ) ) <_ ( 2nd ` ( 1st ` ( F ` ( n + 1 ) ) ) ) /\ ( (
    2nd ` ( 1st ` ( F ` ( n + 1 ) ) ) ) + ( 2nd ` ( F ` ( n + 1 ) ) ) ) <_ ( (
    2nd ` ( 1st ` ( F ` n ) ) ) + ( 2nd ` ( F ` n ) ) ) ) ) ) ) $.
  rmgourslength.2 $e |- ( ph -> E e. RR+ ) $.
  $( For any given positive tolerance some square in the recursion is smaller.
    $)
  rmgourslength $p |- ( ph -> E. l e. NN ( 2nd ` ( F ` l ) ) < E ) $=
    wph vl cv vv cn vv cv cF cfv c2nd cfv cmpt cfv cE clt wbr vl cn wrex vl cv
      cF cfv c2nd cfv cE clt wbr vl cn wrex wph vk cv vv cn vv cv cF cfv c2nd
      cfv cmpt cfv cE clt wbr vk cn wrex vl cv vv cn vv cv cF cfv c2nd cfv
      cmpt cfv cE clt wbr vl cn wrex wph vk cE vv cn vv cv cF cfv c2nd cfv
      cmpt wph cn cr cr cxp crp cxp cW cin cF wf cn crp vv cn vv cv cF cfv
      c2nd cfv cmpt wf wph cn cr cr cxp crp cxp cW cin cF wf vn cv c1 caddc co
      cF cfv c2nd cfv vn cv cF cfv c2nd cfv c2 cdiv co wceq vn cv cF cfv c1st
      cfv c1st cfv vn cv c1 caddc co cF cfv c1st cfv c1st cfv cle wbr vn cv c1
      caddc co cF cfv c1st cfv c1st cfv vn cv c1 caddc co cF cfv c2nd cfv
      caddc co vn cv cF cfv c1st cfv c1st cfv vn cv cF cfv c2nd cfv caddc co
      cle wbr wa vn cv cF cfv c1st cfv c2nd cfv vn cv c1 caddc co cF cfv c1st
      cfv c2nd cfv cle wbr vn cv c1 caddc co cF cfv c1st cfv c2nd cfv vn cv c1
      caddc co cF cfv c2nd cfv caddc co vn cv cF cfv c1st cfv c2nd cfv vn cv
      cF cfv c2nd cfv caddc co cle wbr wa w3a vn cn wral rmgourslength.1
      simpld cn cr cr cxp crp cxp cW cin cF wf vv cn vv cv cF cfv c2nd cfv crp
      cn cr cr cxp crp cxp cW cin cF wf vv cv cn wcel wa vv cv cF cfv c1st cfv
      c1st cfv cr wcel vv cv cF cfv c1st cfv c2nd cfv cr wcel vv cv cF cfv
      c2nd cfv crp wcel cn cr cr cxp crp cxp cW cin cF wf vv cv cn wcel wa vv
      cv cF cfv cW cn cr cr cxp crp cxp cW cin cF wf vv cv cn wcel wa cn cr cr
      cxp crp cxp cW cin vv cv cF cn cr cr cxp crp cxp cW cin cF wf vv cv cn
      wcel simpl cn cr cr cxp crp cxp cW cin cF wf vv cv cn wcel simpr
      ffvelcdmd rmgourstype simp3d fmpttd syl wph vk cv c1 caddc co vv cn vv
      cv cF cfv c2nd cfv cmpt cfv vk cv vv cn vv cv cF cfv c2nd cfv cmpt cfv
      c2 cdiv co wceq vk cn wph vk cv cn wcel wa vk cv c1 caddc co vv cn vv cv
      cF cfv c2nd cfv cmpt cfv vk cv cF cfv c2nd cfv c2 cdiv co vk cv vv cn vv
      cv cF cfv c2nd cfv cmpt cfv c2 cdiv co wph vk cv cn wcel wa vk cv c1
      caddc co vv cn vv cv cF cfv c2nd cfv cmpt cfv vk cv c1 caddc co cF cfv
      c2nd cfv vk cv cF cfv c2nd cfv c2 cdiv co wph vk cv cn wcel wa vk cv c1
      caddc co cn wcel vk cv c1 caddc co vv cn vv cv cF cfv c2nd cfv cmpt cfv
      vk cv c1 caddc co cF cfv c2nd cfv wceq wph vk cv cn wcel wa vk cv wph vk
      cv cn wcel simpr peano2nnd vv vk cv c1 caddc co vv cv cF c2nd vk cv c1
      caddc co vv cv vk cv c1 caddc co wceq id rmws074 syl wph vk cv cn wcel
      wa vk cv c1 caddc co cF cfv c2nd cfv vk cv cF cfv c2nd cfv c2 cdiv co
      wceq vk cv cF cfv c1st cfv c1st cfv vk cv c1 caddc co cF cfv c1st cfv
      c1st cfv cle wbr vk cv c1 caddc co cF cfv c1st cfv c1st cfv vk cv c1
      caddc co cF cfv c2nd cfv caddc co vk cv cF cfv c1st cfv c1st cfv vk cv
      cF cfv c2nd cfv caddc co cle wbr wa vk cv cF cfv c1st cfv c2nd cfv vk cv
      c1 caddc co cF cfv c1st cfv c2nd cfv cle wbr vk cv c1 caddc co cF cfv
      c1st cfv c2nd cfv vk cv c1 caddc co cF cfv c2nd cfv caddc co vk cv cF
      cfv c1st cfv c2nd cfv vk cv cF cfv c2nd cfv caddc co cle wbr wa wph vk
      cv cn wcel wa vn cF vk cv cW wph cn cr cr cxp crp cxp cW cin cF wf vn cv
      c1 caddc co cF cfv c2nd cfv vn cv cF cfv c2nd cfv c2 cdiv co wceq vn cv
      cF cfv c1st cfv c1st cfv vn cv c1 caddc co cF cfv c1st cfv c1st cfv cle
      wbr vn cv c1 caddc co cF cfv c1st cfv c1st cfv vn cv c1 caddc co cF cfv
      c2nd cfv caddc co vn cv cF cfv c1st cfv c1st cfv vn cv cF cfv c2nd cfv
      caddc co cle wbr wa vn cv cF cfv c1st cfv c2nd cfv vn cv c1 caddc co cF
      cfv c1st cfv c2nd cfv cle wbr vn cv c1 caddc co cF cfv c1st cfv c2nd cfv
      vn cv c1 caddc co cF cfv c2nd cfv caddc co vn cv cF cfv c1st cfv c2nd
      cfv vn cv cF cfv c2nd cfv caddc co cle wbr wa w3a vn cn wral wa vk cv cn
      wcel rmgourslength.1 adantr wph vk cv cn wcel simpr rmgoursatstep simp1d
      eqtrd wph vk cv cn wcel wa vk cv vv cn vv cv cF cfv c2nd cfv cmpt cfv vk
      cv cF cfv c2nd cfv c2 cdiv wph vk cv cn wcel wa vk cv cn wcel vk cv vv
      cn vv cv cF cfv c2nd cfv cmpt cfv vk cv cF cfv c2nd cfv wceq wph vk cv
      cn wcel simpr vv vk cv vv cv cF c2nd vk cv vv cv vk cv wceq id rmws074
      syl oveq1d eqtr4d ralrimiva rmgourslength.2 rmgoursshort vk cv vv cn vv
      cv cF cfv c2nd cfv cmpt cfv cE clt wbr vl cv vv cn vv cv cF cfv c2nd cfv
      cmpt cfv cE clt wbr vk vl cn vk cv vl cv wceq vk cv vv cn vv cv cF cfv
      c2nd cfv cmpt vl cv cE clt vk cv vl cv wceq id rmfsx095 cbvrexv sylib
      wph vl cv vv cn vv cv cF cfv c2nd cfv cmpt cfv cE clt wbr vl cv cF cfv
      c2nd cfv cE clt wbr vl cn wph vl cv cn wcel wa vl cv cn wcel vl cv vv cn
      vv cv cF cfv c2nd cfv cmpt cfv cE clt wbr vl cv cF cfv c2nd cfv cE clt
      wbr wb wph vl cv cn wcel simpr vl cv cn wcel vl cv vv cn vv cv cF cfv
      c2nd cfv cmpt cfv vl cv cF cfv c2nd cfv cE clt vv vl cv vv cv cF c2nd vl
      cv vv cv vl cv wceq id rmws074 breq1d syl rexbidva mpbid $.
$}
${
  $d A x $.
  $d B x $.
  $d C x $.
  $( Shared derivation using fvmpt, oveq12d, fveq2d, fveq2d, fveq2d. $)
  rmwt075 $p |- ( A e. NN -> ( ( x e. NN |-> ( ( C ` ( 1st ` ( B ` x ) ) ) + (
    2nd ` ( B ` x ) ) ) ) ` A ) = ( ( C ` ( 1st ` ( B ` A ) ) ) + ( 2nd ` ( B
    ` A ) ) ) ) $=
    vx cA vx cv cB cfv c1st cfv cC cfv vx cv cB cfv c2nd cfv caddc co cA cB
      cfv c1st cfv cC cfv cA cB cfv c2nd cfv caddc co cn vx cn vx cv cB cfv
      c1st cfv cC cfv vx cv cB cfv c2nd cfv caddc co cmpt vx cv cA wceq vx cv
      cB cfv c1st cfv cC cfv cA cB cfv c1st cfv cC cfv vx cv cB cfv c2nd cfv
      cA cB cfv c2nd cfv caddc vx cv cA wceq vx cv cB cfv c1st cfv cA cB cfv
      c1st cfv cC vx cv cA wceq vx cv cB cfv cA cB cfv c1st vx cv cA wceq vx
      cv cA cB vx cv cA wceq id fveq2d fveq2d fveq2d vx cv cA wceq vx cv cB
      cfv cA cB cfv c2nd vx cv cA wceq vx cv cA cB vx cv cA wceq id fveq2d
      fveq2d oveq12d vx cn vx cv cB cfv c1st cfv cC cfv vx cv cB cfv c2nd cfv
      caddc co cmpt eqid cA cB cfv c1st cfv cC cfv cA cB cfv c2nd cfv caddc
      ovex fvmpt $.
$}


${
  $d n v k l a $.
  $d n F $.
  $d n W $.
  $d v F $.
  $d v W $.
  $d k F $.
  $d k W $.
  $d l F $.
  $d l W $.
  $d a F $.
  $d a W $.
  $d k ph $.
  $d l ph $.
  $d a ph $.
  rmgoursaxisx.1 $e |- ( ph -> ( F : NN --> ( ( ( RR X. RR ) X. RR+ ) i^i W )
    /\ A. n e. NN ( ( 2nd ` ( F ` ( n + 1 ) ) ) = ( ( 2nd ` ( F ` n ) ) / 2 )
    /\ ( ( 1st ` ( 1st ` ( F ` n ) ) ) <_ ( 1st ` ( 1st ` ( F ` ( n + 1 ) ) )
    ) /\ ( ( 1st ` ( 1st ` ( F ` ( n + 1 ) ) ) ) + ( 2nd ` ( F ` ( n + 1 ) ) )
    ) <_ ( ( 1st ` ( 1st ` ( F ` n ) ) ) + ( 2nd ` ( F ` n ) ) ) ) /\ ( ( 2nd
    ` ( 1st ` ( F ` n ) ) ) <_ ( 2nd ` ( 1st ` ( F ` ( n + 1 ) ) ) ) /\ ( (
    2nd ` ( 1st ` ( F ` ( n + 1 ) ) ) ) + ( 2nd ` ( F ` ( n + 1 ) ) ) ) <_ ( (
    2nd ` ( 1st ` ( F ` n ) ) ) + ( 2nd ` ( F ` n ) ) ) ) ) ) ) $.
  $( All nested squares have a common x coordinate. $)
  rmgoursaxisx $p |- ( ph -> E. a e. RR A. l e. NN a e. ( ( 1st ` ( 1st ` ( F
    ` l ) ) ) [,] ( ( 1st ` ( 1st ` ( F ` l ) ) ) + ( 2nd ` ( F ` l ) ) ) ) )
    $=
    wph va cv vl cv vv cn vv cv cF cfv c1st cfv c1st cfv cmpt cfv vl cv vv cn
      vv cv cF cfv c1st cfv c1st cfv vv cv cF cfv c2nd cfv caddc co cmpt cfv
      cicc co wcel vl cn wral va cr wrex va cv vl cv cF cfv c1st cfv c1st cfv
      vl cv cF cfv c1st cfv c1st cfv vl cv cF cfv c2nd cfv caddc co cicc co
      wcel vl cn wral va cr wrex wph vk vv cn vv cv cF cfv c1st cfv c1st cfv
      cmpt vv cn vv cv cF cfv c1st cfv c1st cfv vv cv cF cfv c2nd cfv caddc co
      cmpt va vl wph vk cv cn wcel wa vk cv vv cn vv cv cF cfv c1st cfv c1st
      cfv cmpt cfv vk cv cF cfv c1st cfv c1st cfv cr wph vk cv cn wcel wa vk
      cv cn wcel vk cv vv cn vv cv cF cfv c1st cfv c1st cfv cmpt cfv vk cv cF
      cfv c1st cfv c1st cfv wceq wph vk cv cn wcel simpr vv vk cv vv cv cF cfv
      c1st c1st vk cv cF cfv vv vk cv cF rmfsx038 rmws074 syl wph vk cv cn
      wcel wa vk cv cF cfv c1st cfv c1st cfv cr wcel vk cv cF cfv c1st cfv
      c2nd cfv cr wcel vk cv cF cfv c2nd cfv crp wcel wph vk cv cn wcel wa vn
      cF vk cv cW wph cn cr cr cxp crp cxp cW cin cF wf vn cv c1 caddc co cF
      cfv c2nd cfv vn cv cF cfv c2nd cfv c2 cdiv co wceq vn cv cF cfv c1st cfv
      c1st cfv vn cv c1 caddc co cF cfv c1st cfv c1st cfv cle wbr vn cv c1
      caddc co cF cfv c1st cfv c1st cfv vn cv c1 caddc co cF cfv c2nd cfv
      caddc co vn cv cF cfv c1st cfv c1st cfv vn cv cF cfv c2nd cfv caddc co
      cle wbr wa vn cv cF cfv c1st cfv c2nd cfv vn cv c1 caddc co cF cfv c1st
      cfv c2nd cfv cle wbr vn cv c1 caddc co cF cfv c1st cfv c2nd cfv vn cv c1
      caddc co cF cfv c2nd cfv caddc co vn cv cF cfv c1st cfv c2nd cfv vn cv
      cF cfv c2nd cfv caddc co cle wbr wa w3a vn cn wral wa vk cv cn wcel
      rmgoursaxisx.1 adantr wph vk cv cn wcel simpr rmgoursattr simp1d eqeltrd
      wph vk cv cn wcel wa vk cv vv cn vv cv cF cfv c1st cfv c1st cfv vv cv cF
      cfv c2nd cfv caddc co cmpt cfv vk cv cF cfv c1st cfv c1st cfv vk cv cF
      cfv c2nd cfv caddc co cr wph vk cv cn wcel wa vk cv cn wcel vk cv vv cn
      vv cv cF cfv c1st cfv c1st cfv vv cv cF cfv c2nd cfv caddc co cmpt cfv
      vk cv cF cfv c1st cfv c1st cfv vk cv cF cfv c2nd cfv caddc co wceq wph
      vk cv cn wcel simpr vv vk cv cF c1st rmwt075 syl wph vk cv cn wcel wa vk
      cv cF cfv c1st cfv c1st cfv vk cv cF cfv c2nd cfv wph vk cv cn wcel wa
      vk cv cF cfv c1st cfv c1st cfv cr wcel vk cv cF cfv c1st cfv c2nd cfv cr
      wcel vk cv cF cfv c2nd cfv crp wcel wph vk cv cn wcel wa vn cF vk cv cW
      wph cn cr cr cxp crp cxp cW cin cF wf vn cv c1 caddc co cF cfv c2nd cfv
      vn cv cF cfv c2nd cfv c2 cdiv co wceq vn cv cF cfv c1st cfv c1st cfv vn
      cv c1 caddc co cF cfv c1st cfv c1st cfv cle wbr vn cv c1 caddc co cF cfv
      c1st cfv c1st cfv vn cv c1 caddc co cF cfv c2nd cfv caddc co vn cv cF
      cfv c1st cfv c1st cfv vn cv cF cfv c2nd cfv caddc co cle wbr wa vn cv cF
      cfv c1st cfv c2nd cfv vn cv c1 caddc co cF cfv c1st cfv c2nd cfv cle wbr
      vn cv c1 caddc co cF cfv c1st cfv c2nd cfv vn cv c1 caddc co cF cfv c2nd
      cfv caddc co vn cv cF cfv c1st cfv c2nd cfv vn cv cF cfv c2nd cfv caddc
      co cle wbr wa w3a vn cn wral wa vk cv cn wcel rmgoursaxisx.1 adantr wph
      vk cv cn wcel simpr rmgoursattr simp1d wph vk cv cn wcel wa vk cv cF cfv
      c1st cfv c1st cfv cr wcel vk cv cF cfv c1st cfv c2nd cfv cr wcel vk cv
      cF cfv c2nd cfv crp wcel wph vk cv cn wcel wa vn cF vk cv cW wph cn cr
      cr cxp crp cxp cW cin cF wf vn cv c1 caddc co cF cfv c2nd cfv vn cv cF
      cfv c2nd cfv c2 cdiv co wceq vn cv cF cfv c1st cfv c1st cfv vn cv c1
      caddc co cF cfv c1st cfv c1st cfv cle wbr vn cv c1 caddc co cF cfv c1st
      cfv c1st cfv vn cv c1 caddc co cF cfv c2nd cfv caddc co vn cv cF cfv
      c1st cfv c1st cfv vn cv cF cfv c2nd cfv caddc co cle wbr wa vn cv cF cfv
      c1st cfv c2nd cfv vn cv c1 caddc co cF cfv c1st cfv c2nd cfv cle wbr vn
      cv c1 caddc co cF cfv c1st cfv c2nd cfv vn cv c1 caddc co cF cfv c2nd
      cfv caddc co vn cv cF cfv c1st cfv c2nd cfv vn cv cF cfv c2nd cfv caddc
      co cle wbr wa w3a vn cn wral wa vk cv cn wcel rmgoursaxisx.1 adantr wph
      vk cv cn wcel simpr rmgoursattr simp3d rmut039 eqeltrd wph vk cv cn wcel
      wa vk cv vv cn vv cv cF cfv c1st cfv c1st cfv cmpt cfv vk cv vv cn vv cv
      cF cfv c1st cfv c1st cfv vv cv cF cfv c2nd cfv caddc co cmpt cfv cle wbr
      vk cv cF cfv c1st cfv c1st cfv vk cv cF cfv c1st cfv c1st cfv vk cv cF
      cfv c2nd cfv caddc co cle wbr wph vk cv cn wcel wa vk cv cF cfv c1st cfv
      c1st cfv vk cv cF cfv c1st cfv c1st cfv vk cv cF cfv c2nd cfv caddc co
      wph vk cv cn wcel wa vk cv cF cfv c1st cfv c1st cfv cr wcel vk cv cF cfv
      c1st cfv c2nd cfv cr wcel vk cv cF cfv c2nd cfv crp wcel wph vk cv cn
      wcel wa vn cF vk cv cW wph cn cr cr cxp crp cxp cW cin cF wf vn cv c1
      caddc co cF cfv c2nd cfv vn cv cF cfv c2nd cfv c2 cdiv co wceq vn cv cF
      cfv c1st cfv c1st cfv vn cv c1 caddc co cF cfv c1st cfv c1st cfv cle wbr
      vn cv c1 caddc co cF cfv c1st cfv c1st cfv vn cv c1 caddc co cF cfv c2nd
      cfv caddc co vn cv cF cfv c1st cfv c1st cfv vn cv cF cfv c2nd cfv caddc
      co cle wbr wa vn cv cF cfv c1st cfv c2nd cfv vn cv c1 caddc co cF cfv
      c1st cfv c2nd cfv cle wbr vn cv c1 caddc co cF cfv c1st cfv c2nd cfv vn
      cv c1 caddc co cF cfv c2nd cfv caddc co vn cv cF cfv c1st cfv c2nd cfv
      vn cv cF cfv c2nd cfv caddc co cle wbr wa w3a vn cn wral wa vk cv cn
      wcel rmgoursaxisx.1 adantr wph vk cv cn wcel simpr rmgoursattr simp1d
      wph vk cv cn wcel wa vk cv cF cfv c1st cfv c1st cfv vk cv cF cfv c2nd
      cfv wph vk cv cn wcel wa vk cv cF cfv c1st cfv c1st cfv cr wcel vk cv cF
      cfv c1st cfv c2nd cfv cr wcel vk cv cF cfv c2nd cfv crp wcel wph vk cv
      cn wcel wa vn cF vk cv cW wph cn cr cr cxp crp cxp cW cin cF wf vn cv c1
      caddc co cF cfv c2nd cfv vn cv cF cfv c2nd cfv c2 cdiv co wceq vn cv cF
      cfv c1st cfv c1st cfv vn cv c1 caddc co cF cfv c1st cfv c1st cfv cle wbr
      vn cv c1 caddc co cF cfv c1st cfv c1st cfv vn cv c1 caddc co cF cfv c2nd
      cfv caddc co vn cv cF cfv c1st cfv c1st cfv vn cv cF cfv c2nd cfv caddc
      co cle wbr wa vn cv cF cfv c1st cfv c2nd cfv vn cv c1 caddc co cF cfv
      c1st cfv c2nd cfv cle wbr vn cv c1 caddc co cF cfv c1st cfv c2nd cfv vn
      cv c1 caddc co cF cfv c2nd cfv caddc co vn cv cF cfv c1st cfv c2nd cfv
      vn cv cF cfv c2nd cfv caddc co cle wbr wa w3a vn cn wral wa vk cv cn
      wcel rmgoursaxisx.1 adantr wph vk cv cn wcel simpr rmgoursattr simp1d
      wph vk cv cn wcel wa vk cv cF cfv c1st cfv c1st cfv cr wcel vk cv cF cfv
      c1st cfv c2nd cfv cr wcel vk cv cF cfv c2nd cfv crp wcel wph vk cv cn
      wcel wa vn cF vk cv cW wph cn cr cr cxp crp cxp cW cin cF wf vn cv c1
      caddc co cF cfv c2nd cfv vn cv cF cfv c2nd cfv c2 cdiv co wceq vn cv cF
      cfv c1st cfv c1st cfv vn cv c1 caddc co cF cfv c1st cfv c1st cfv cle wbr
      vn cv c1 caddc co cF cfv c1st cfv c1st cfv vn cv c1 caddc co cF cfv c2nd
      cfv caddc co vn cv cF cfv c1st cfv c1st cfv vn cv cF cfv c2nd cfv caddc
      co cle wbr wa vn cv cF cfv c1st cfv c2nd cfv vn cv c1 caddc co cF cfv
      c1st cfv c2nd cfv cle wbr vn cv c1 caddc co cF cfv c1st cfv c2nd cfv vn
      cv c1 caddc co cF cfv c2nd cfv caddc co vn cv cF cfv c1st cfv c2nd cfv
      vn cv cF cfv c2nd cfv caddc co cle wbr wa w3a vn cn wral wa vk cv cn
      wcel rmgoursaxisx.1 adantr wph vk cv cn wcel simpr rmgoursattr simp3d
      rmut039 wph vk cv cn wcel wa vk cv cF cfv c1st cfv c1st cfv vk cv cF cfv
      c2nd cfv wph vk cv cn wcel wa vk cv cF cfv c1st cfv c1st cfv cr wcel vk
      cv cF cfv c1st cfv c2nd cfv cr wcel vk cv cF cfv c2nd cfv crp wcel wph
      vk cv cn wcel wa vn cF vk cv cW wph cn cr cr cxp crp cxp cW cin cF wf vn
      cv c1 caddc co cF cfv c2nd cfv vn cv cF cfv c2nd cfv c2 cdiv co wceq vn
      cv cF cfv c1st cfv c1st cfv vn cv c1 caddc co cF cfv c1st cfv c1st cfv
      cle wbr vn cv c1 caddc co cF cfv c1st cfv c1st cfv vn cv c1 caddc co cF
      cfv c2nd cfv caddc co vn cv cF cfv c1st cfv c1st cfv vn cv cF cfv c2nd
      cfv caddc co cle wbr wa vn cv cF cfv c1st cfv c2nd cfv vn cv c1 caddc co
      cF cfv c1st cfv c2nd cfv cle wbr vn cv c1 caddc co cF cfv c1st cfv c2nd
      cfv vn cv c1 caddc co cF cfv c2nd cfv caddc co vn cv cF cfv c1st cfv
      c2nd cfv vn cv cF cfv c2nd cfv caddc co cle wbr wa w3a vn cn wral wa vk
      cv cn wcel rmgoursaxisx.1 adantr wph vk cv cn wcel simpr rmgoursattr
      simp1d wph vk cv cn wcel wa vk cv cF cfv c1st cfv c1st cfv cr wcel vk cv
      cF cfv c1st cfv c2nd cfv cr wcel vk cv cF cfv c2nd cfv crp wcel wph vk
      cv cn wcel wa vn cF vk cv cW wph cn cr cr cxp crp cxp cW cin cF wf vn cv
      c1 caddc co cF cfv c2nd cfv vn cv cF cfv c2nd cfv c2 cdiv co wceq vn cv
      cF cfv c1st cfv c1st cfv vn cv c1 caddc co cF cfv c1st cfv c1st cfv cle
      wbr vn cv c1 caddc co cF cfv c1st cfv c1st cfv vn cv c1 caddc co cF cfv
      c2nd cfv caddc co vn cv cF cfv c1st cfv c1st cfv vn cv cF cfv c2nd cfv
      caddc co cle wbr wa vn cv cF cfv c1st cfv c2nd cfv vn cv c1 caddc co cF
      cfv c1st cfv c2nd cfv cle wbr vn cv c1 caddc co cF cfv c1st cfv c2nd cfv
      vn cv c1 caddc co cF cfv c2nd cfv caddc co vn cv cF cfv c1st cfv c2nd
      cfv vn cv cF cfv c2nd cfv caddc co cle wbr wa w3a vn cn wral wa vk cv cn
      wcel rmgoursaxisx.1 adantr wph vk cv cn wcel simpr rmgoursattr simp3d
      ltaddrpd ltled wph vk cv cn wcel wa vk cv vv cn vv cv cF cfv c1st cfv
      c1st cfv cmpt cfv vk cv cF cfv c1st cfv c1st cfv vk cv vv cn vv cv cF
      cfv c1st cfv c1st cfv vv cv cF cfv c2nd cfv caddc co cmpt cfv vk cv cF
      cfv c1st cfv c1st cfv vk cv cF cfv c2nd cfv caddc co cle wph vk cv cn
      wcel wa vk cv cn wcel vk cv vv cn vv cv cF cfv c1st cfv c1st cfv cmpt
      cfv vk cv cF cfv c1st cfv c1st cfv wceq wph vk cv cn wcel simpr vv vk cv
      vv cv cF cfv c1st c1st vk cv cF cfv vv vk cv cF rmfsx038 rmws074 syl wph
      vk cv cn wcel wa vk cv cn wcel vk cv vv cn vv cv cF cfv c1st cfv c1st
      cfv vv cv cF cfv c2nd cfv caddc co cmpt cfv vk cv cF cfv c1st cfv c1st
      cfv vk cv cF cfv c2nd cfv caddc co wceq wph vk cv cn wcel simpr vv vk cv
      cF c1st rmwt075 syl breq12d mpbird wph vk cv cn wcel wa vk cv vv cn vv
      cv cF cfv c1st cfv c1st cfv cmpt cfv vk cv c1 caddc co vv cn vv cv cF
      cfv c1st cfv c1st cfv cmpt cfv cle wbr vk cv cF cfv c1st cfv c1st cfv vk
      cv c1 caddc co cF cfv c1st cfv c1st cfv cle wbr wph vk cv cn wcel wa vk
      cv cF cfv c1st cfv c1st cfv vk cv c1 caddc co cF cfv c1st cfv c1st cfv
      cle wbr vk cv c1 caddc co cF cfv c1st cfv c1st cfv vk cv c1 caddc co cF
      cfv c2nd cfv caddc co vk cv cF cfv c1st cfv c1st cfv vk cv cF cfv c2nd
      cfv caddc co cle wbr wph vk cv cn wcel wa vk cv c1 caddc co cF cfv c2nd
      cfv vk cv cF cfv c2nd cfv c2 cdiv co wceq vk cv cF cfv c1st cfv c1st cfv
      vk cv c1 caddc co cF cfv c1st cfv c1st cfv cle wbr vk cv c1 caddc co cF
      cfv c1st cfv c1st cfv vk cv c1 caddc co cF cfv c2nd cfv caddc co vk cv
      cF cfv c1st cfv c1st cfv vk cv cF cfv c2nd cfv caddc co cle wbr wa vk cv
      cF cfv c1st cfv c2nd cfv vk cv c1 caddc co cF cfv c1st cfv c2nd cfv cle
      wbr vk cv c1 caddc co cF cfv c1st cfv c2nd cfv vk cv c1 caddc co cF cfv
      c2nd cfv caddc co vk cv cF cfv c1st cfv c2nd cfv vk cv cF cfv c2nd cfv
      caddc co cle wbr wa wph vk cv cn wcel wa vn cF vk cv cW wph cn cr cr cxp
      crp cxp cW cin cF wf vn cv c1 caddc co cF cfv c2nd cfv vn cv cF cfv c2nd
      cfv c2 cdiv co wceq vn cv cF cfv c1st cfv c1st cfv vn cv c1 caddc co cF
      cfv c1st cfv c1st cfv cle wbr vn cv c1 caddc co cF cfv c1st cfv c1st cfv
      vn cv c1 caddc co cF cfv c2nd cfv caddc co vn cv cF cfv c1st cfv c1st
      cfv vn cv cF cfv c2nd cfv caddc co cle wbr wa vn cv cF cfv c1st cfv c2nd
      cfv vn cv c1 caddc co cF cfv c1st cfv c2nd cfv cle wbr vn cv c1 caddc co
      cF cfv c1st cfv c2nd cfv vn cv c1 caddc co cF cfv c2nd cfv caddc co vn
      cv cF cfv c1st cfv c2nd cfv vn cv cF cfv c2nd cfv caddc co cle wbr wa
      w3a vn cn wral wa vk cv cn wcel rmgoursaxisx.1 adantr wph vk cv cn wcel
      simpr rmgoursatstep simp2d simpld wph vk cv cn wcel wa vk cv vv cn vv cv
      cF cfv c1st cfv c1st cfv cmpt cfv vk cv cF cfv c1st cfv c1st cfv vk cv
      c1 caddc co vv cn vv cv cF cfv c1st cfv c1st cfv cmpt cfv vk cv c1 caddc
      co cF cfv c1st cfv c1st cfv cle wph vk cv cn wcel wa vk cv cn wcel vk cv
      vv cn vv cv cF cfv c1st cfv c1st cfv cmpt cfv vk cv cF cfv c1st cfv c1st
      cfv wceq wph vk cv cn wcel simpr vv vk cv vv cv cF cfv c1st c1st vk cv
      cF cfv vv vk cv cF rmfsx038 rmws074 syl wph vk cv cn wcel wa vk cv c1
      caddc co cn wcel vk cv c1 caddc co vv cn vv cv cF cfv c1st cfv c1st cfv
      cmpt cfv vk cv c1 caddc co cF cfv c1st cfv c1st cfv wceq wph vk cv cn
      wcel wa vk cv wph vk cv cn wcel simpr peano2nnd vv vk cv c1 caddc co vv
      cv cF cfv c1st c1st vk cv c1 caddc co cF cfv vv vk cv c1 caddc co cF
      rmfsx038 rmws074 syl breq12d mpbird wph vk cv cn wcel wa vk cv c1 caddc
      co vv cn vv cv cF cfv c1st cfv c1st cfv vv cv cF cfv c2nd cfv caddc co
      cmpt cfv vk cv vv cn vv cv cF cfv c1st cfv c1st cfv vv cv cF cfv c2nd
      cfv caddc co cmpt cfv cle wbr vk cv c1 caddc co cF cfv c1st cfv c1st cfv
      vk cv c1 caddc co cF cfv c2nd cfv caddc co vk cv cF cfv c1st cfv c1st
      cfv vk cv cF cfv c2nd cfv caddc co cle wbr wph vk cv cn wcel wa vk cv cF
      cfv c1st cfv c1st cfv vk cv c1 caddc co cF cfv c1st cfv c1st cfv cle wbr
      vk cv c1 caddc co cF cfv c1st cfv c1st cfv vk cv c1 caddc co cF cfv c2nd
      cfv caddc co vk cv cF cfv c1st cfv c1st cfv vk cv cF cfv c2nd cfv caddc
      co cle wbr wph vk cv cn wcel wa vk cv c1 caddc co cF cfv c2nd cfv vk cv
      cF cfv c2nd cfv c2 cdiv co wceq vk cv cF cfv c1st cfv c1st cfv vk cv c1
      caddc co cF cfv c1st cfv c1st cfv cle wbr vk cv c1 caddc co cF cfv c1st
      cfv c1st cfv vk cv c1 caddc co cF cfv c2nd cfv caddc co vk cv cF cfv
      c1st cfv c1st cfv vk cv cF cfv c2nd cfv caddc co cle wbr wa vk cv cF cfv
      c1st cfv c2nd cfv vk cv c1 caddc co cF cfv c1st cfv c2nd cfv cle wbr vk
      cv c1 caddc co cF cfv c1st cfv c2nd cfv vk cv c1 caddc co cF cfv c2nd
      cfv caddc co vk cv cF cfv c1st cfv c2nd cfv vk cv cF cfv c2nd cfv caddc
      co cle wbr wa wph vk cv cn wcel wa vn cF vk cv cW wph cn cr cr cxp crp
      cxp cW cin cF wf vn cv c1 caddc co cF cfv c2nd cfv vn cv cF cfv c2nd cfv
      c2 cdiv co wceq vn cv cF cfv c1st cfv c1st cfv vn cv c1 caddc co cF cfv
      c1st cfv c1st cfv cle wbr vn cv c1 caddc co cF cfv c1st cfv c1st cfv vn
      cv c1 caddc co cF cfv c2nd cfv caddc co vn cv cF cfv c1st cfv c1st cfv
      vn cv cF cfv c2nd cfv caddc co cle wbr wa vn cv cF cfv c1st cfv c2nd cfv
      vn cv c1 caddc co cF cfv c1st cfv c2nd cfv cle wbr vn cv c1 caddc co cF
      cfv c1st cfv c2nd cfv vn cv c1 caddc co cF cfv c2nd cfv caddc co vn cv
      cF cfv c1st cfv c2nd cfv vn cv cF cfv c2nd cfv caddc co cle wbr wa w3a
      vn cn wral wa vk cv cn wcel rmgoursaxisx.1 adantr wph vk cv cn wcel
      simpr rmgoursatstep simp2d simprd wph vk cv cn wcel wa vk cv c1 caddc co
      vv cn vv cv cF cfv c1st cfv c1st cfv vv cv cF cfv c2nd cfv caddc co cmpt
      cfv vk cv c1 caddc co cF cfv c1st cfv c1st cfv vk cv c1 caddc co cF cfv
      c2nd cfv caddc co vk cv vv cn vv cv cF cfv c1st cfv c1st cfv vv cv cF
      cfv c2nd cfv caddc co cmpt cfv vk cv cF cfv c1st cfv c1st cfv vk cv cF
      cfv c2nd cfv caddc co cle wph vk cv cn wcel wa vk cv c1 caddc co cn wcel
      vk cv c1 caddc co vv cn vv cv cF cfv c1st cfv c1st cfv vv cv cF cfv c2nd
      cfv caddc co cmpt cfv vk cv c1 caddc co cF cfv c1st cfv c1st cfv vk cv
      c1 caddc co cF cfv c2nd cfv caddc co wceq wph vk cv cn wcel wa vk cv wph
      vk cv cn wcel simpr peano2nnd vv vk cv c1 caddc co cF c1st rmwt075 syl
      wph vk cv cn wcel wa vk cv cn wcel vk cv vv cn vv cv cF cfv c1st cfv
      c1st cfv vv cv cF cfv c2nd cfv caddc co cmpt cfv vk cv cF cfv c1st cfv
      c1st cfv vk cv cF cfv c2nd cfv caddc co wceq wph vk cv cn wcel simpr vv
      vk cv cF c1st rmwt075 syl breq12d mpbird rmgoursinterval va cv vl cv vv
      cn vv cv cF cfv c1st cfv c1st cfv cmpt cfv vl cv vv cn vv cv cF cfv c1st
      cfv c1st cfv vv cv cF cfv c2nd cfv caddc co cmpt cfv cicc co wcel vl cn
      wral va cv vl cv cF cfv c1st cfv c1st cfv vl cv cF cfv c1st cfv c1st cfv
      vl cv cF cfv c2nd cfv caddc co cicc co wcel vl cn wral va cr va cv vl cv
      vv cn vv cv cF cfv c1st cfv c1st cfv cmpt cfv vl cv vv cn vv cv cF cfv
      c1st cfv c1st cfv vv cv cF cfv c2nd cfv caddc co cmpt cfv cicc co wcel
      va cv vl cv cF cfv c1st cfv c1st cfv vl cv cF cfv c1st cfv c1st cfv vl
      cv cF cfv c2nd cfv caddc co cicc co wcel vl cn vl cv cn wcel vl cv vv cn
      vv cv cF cfv c1st cfv c1st cfv cmpt cfv vl cv vv cn vv cv cF cfv c1st
      cfv c1st cfv vv cv cF cfv c2nd cfv caddc co cmpt cfv cicc co vl cv cF
      cfv c1st cfv c1st cfv vl cv cF cfv c1st cfv c1st cfv vl cv cF cfv c2nd
      cfv caddc co cicc co va cv vl cv cn wcel vl cv vv cn vv cv cF cfv c1st
      cfv c1st cfv cmpt cfv vl cv cF cfv c1st cfv c1st cfv vl cv vv cn vv cv
      cF cfv c1st cfv c1st cfv vv cv cF cfv c2nd cfv caddc co cmpt cfv vl cv
      cF cfv c1st cfv c1st cfv vl cv cF cfv c2nd cfv caddc co cicc vv vl cv vv
      cv cF cfv c1st c1st vl cv cF cfv vv vl cv cF rmfsx038 rmws074 vv vl cv
      cF c1st rmwt075 oveq12d eleq2d ralbiia rexbii sylib $.
$}

${
  $d n v k l a $.
  $d n F $.
  $d n W $.
  $d v F $.
  $d v W $.
  $d k F $.
  $d k W $.
  $d l F $.
  $d l W $.
  $d a F $.
  $d a W $.
  $d k ph $.
  $d l ph $.
  $d a ph $.
  rmgoursaxisy.1 $e |- ( ph -> ( F : NN --> ( ( ( RR X. RR ) X. RR+ ) i^i W )
    /\ A. n e. NN ( ( 2nd ` ( F ` ( n + 1 ) ) ) = ( ( 2nd ` ( F ` n ) ) / 2 )
    /\ ( ( 1st ` ( 1st ` ( F ` n ) ) ) <_ ( 1st ` ( 1st ` ( F ` ( n + 1 ) ) )
    ) /\ ( ( 1st ` ( 1st ` ( F ` ( n + 1 ) ) ) ) + ( 2nd ` ( F ` ( n + 1 ) ) )
    ) <_ ( ( 1st ` ( 1st ` ( F ` n ) ) ) + ( 2nd ` ( F ` n ) ) ) ) /\ ( ( 2nd
    ` ( 1st ` ( F ` n ) ) ) <_ ( 2nd ` ( 1st ` ( F ` ( n + 1 ) ) ) ) /\ ( (
    2nd ` ( 1st ` ( F ` ( n + 1 ) ) ) ) + ( 2nd ` ( F ` ( n + 1 ) ) ) ) <_ ( (
    2nd ` ( 1st ` ( F ` n ) ) ) + ( 2nd ` ( F ` n ) ) ) ) ) ) ) $.
  $( All nested squares have a common y coordinate. $)
  rmgoursaxisy $p |- ( ph -> E. a e. RR A. l e. NN a e. ( ( 2nd ` ( 1st ` ( F
    ` l ) ) ) [,] ( ( 2nd ` ( 1st ` ( F ` l ) ) ) + ( 2nd ` ( F ` l ) ) ) ) )
    $=
    wph va cv vl cv vv cn vv cv cF cfv c1st cfv c2nd cfv cmpt cfv vl cv vv cn
      vv cv cF cfv c1st cfv c2nd cfv vv cv cF cfv c2nd cfv caddc co cmpt cfv
      cicc co wcel vl cn wral va cr wrex va cv vl cv cF cfv c1st cfv c2nd cfv
      vl cv cF cfv c1st cfv c2nd cfv vl cv cF cfv c2nd cfv caddc co cicc co
      wcel vl cn wral va cr wrex wph vk vv cn vv cv cF cfv c1st cfv c2nd cfv
      cmpt vv cn vv cv cF cfv c1st cfv c2nd cfv vv cv cF cfv c2nd cfv caddc co
      cmpt va vl wph vk cv cn wcel wa vk cv vv cn vv cv cF cfv c1st cfv c2nd
      cfv cmpt cfv vk cv cF cfv c1st cfv c2nd cfv cr wph vk cv cn wcel wa vk
      cv cn wcel vk cv vv cn vv cv cF cfv c1st cfv c2nd cfv cmpt cfv vk cv cF
      cfv c1st cfv c2nd cfv wceq wph vk cv cn wcel simpr vv vk cv vv cv cF cfv
      c1st c2nd vk cv cF cfv vv vk cv cF rmfsx038 rmws074 syl wph vk cv cn
      wcel wa vk cv cF cfv c1st cfv c1st cfv cr wcel vk cv cF cfv c1st cfv
      c2nd cfv cr wcel vk cv cF cfv c2nd cfv crp wcel wph vk cv cn wcel wa vn
      cF vk cv cW wph cn cr cr cxp crp cxp cW cin cF wf vn cv c1 caddc co cF
      cfv c2nd cfv vn cv cF cfv c2nd cfv c2 cdiv co wceq vn cv cF cfv c1st cfv
      c1st cfv vn cv c1 caddc co cF cfv c1st cfv c1st cfv cle wbr vn cv c1
      caddc co cF cfv c1st cfv c1st cfv vn cv c1 caddc co cF cfv c2nd cfv
      caddc co vn cv cF cfv c1st cfv c1st cfv vn cv cF cfv c2nd cfv caddc co
      cle wbr wa vn cv cF cfv c1st cfv c2nd cfv vn cv c1 caddc co cF cfv c1st
      cfv c2nd cfv cle wbr vn cv c1 caddc co cF cfv c1st cfv c2nd cfv vn cv c1
      caddc co cF cfv c2nd cfv caddc co vn cv cF cfv c1st cfv c2nd cfv vn cv
      cF cfv c2nd cfv caddc co cle wbr wa w3a vn cn wral wa vk cv cn wcel
      rmgoursaxisy.1 adantr wph vk cv cn wcel simpr rmgoursattr simp2d eqeltrd
      wph vk cv cn wcel wa vk cv vv cn vv cv cF cfv c1st cfv c2nd cfv vv cv cF
      cfv c2nd cfv caddc co cmpt cfv vk cv cF cfv c1st cfv c2nd cfv vk cv cF
      cfv c2nd cfv caddc co cr wph vk cv cn wcel wa vk cv cn wcel vk cv vv cn
      vv cv cF cfv c1st cfv c2nd cfv vv cv cF cfv c2nd cfv caddc co cmpt cfv
      vk cv cF cfv c1st cfv c2nd cfv vk cv cF cfv c2nd cfv caddc co wceq wph
      vk cv cn wcel simpr vv vk cv cF c2nd rmwt075 syl wph vk cv cn wcel wa vk
      cv cF cfv c1st cfv c2nd cfv vk cv cF cfv c2nd cfv wph vk cv cn wcel wa
      vk cv cF cfv c1st cfv c1st cfv cr wcel vk cv cF cfv c1st cfv c2nd cfv cr
      wcel vk cv cF cfv c2nd cfv crp wcel wph vk cv cn wcel wa vn cF vk cv cW
      wph cn cr cr cxp crp cxp cW cin cF wf vn cv c1 caddc co cF cfv c2nd cfv
      vn cv cF cfv c2nd cfv c2 cdiv co wceq vn cv cF cfv c1st cfv c1st cfv vn
      cv c1 caddc co cF cfv c1st cfv c1st cfv cle wbr vn cv c1 caddc co cF cfv
      c1st cfv c1st cfv vn cv c1 caddc co cF cfv c2nd cfv caddc co vn cv cF
      cfv c1st cfv c1st cfv vn cv cF cfv c2nd cfv caddc co cle wbr wa vn cv cF
      cfv c1st cfv c2nd cfv vn cv c1 caddc co cF cfv c1st cfv c2nd cfv cle wbr
      vn cv c1 caddc co cF cfv c1st cfv c2nd cfv vn cv c1 caddc co cF cfv c2nd
      cfv caddc co vn cv cF cfv c1st cfv c2nd cfv vn cv cF cfv c2nd cfv caddc
      co cle wbr wa w3a vn cn wral wa vk cv cn wcel rmgoursaxisy.1 adantr wph
      vk cv cn wcel simpr rmgoursattr simp2d wph vk cv cn wcel wa vk cv cF cfv
      c1st cfv c1st cfv cr wcel vk cv cF cfv c1st cfv c2nd cfv cr wcel vk cv
      cF cfv c2nd cfv crp wcel wph vk cv cn wcel wa vn cF vk cv cW wph cn cr
      cr cxp crp cxp cW cin cF wf vn cv c1 caddc co cF cfv c2nd cfv vn cv cF
      cfv c2nd cfv c2 cdiv co wceq vn cv cF cfv c1st cfv c1st cfv vn cv c1
      caddc co cF cfv c1st cfv c1st cfv cle wbr vn cv c1 caddc co cF cfv c1st
      cfv c1st cfv vn cv c1 caddc co cF cfv c2nd cfv caddc co vn cv cF cfv
      c1st cfv c1st cfv vn cv cF cfv c2nd cfv caddc co cle wbr wa vn cv cF cfv
      c1st cfv c2nd cfv vn cv c1 caddc co cF cfv c1st cfv c2nd cfv cle wbr vn
      cv c1 caddc co cF cfv c1st cfv c2nd cfv vn cv c1 caddc co cF cfv c2nd
      cfv caddc co vn cv cF cfv c1st cfv c2nd cfv vn cv cF cfv c2nd cfv caddc
      co cle wbr wa w3a vn cn wral wa vk cv cn wcel rmgoursaxisy.1 adantr wph
      vk cv cn wcel simpr rmgoursattr simp3d rmut039 eqeltrd wph vk cv cn wcel
      wa vk cv vv cn vv cv cF cfv c1st cfv c2nd cfv cmpt cfv vk cv vv cn vv cv
      cF cfv c1st cfv c2nd cfv vv cv cF cfv c2nd cfv caddc co cmpt cfv cle wbr
      vk cv cF cfv c1st cfv c2nd cfv vk cv cF cfv c1st cfv c2nd cfv vk cv cF
      cfv c2nd cfv caddc co cle wbr wph vk cv cn wcel wa vk cv cF cfv c1st cfv
      c2nd cfv vk cv cF cfv c1st cfv c2nd cfv vk cv cF cfv c2nd cfv caddc co
      wph vk cv cn wcel wa vk cv cF cfv c1st cfv c1st cfv cr wcel vk cv cF cfv
      c1st cfv c2nd cfv cr wcel vk cv cF cfv c2nd cfv crp wcel wph vk cv cn
      wcel wa vn cF vk cv cW wph cn cr cr cxp crp cxp cW cin cF wf vn cv c1
      caddc co cF cfv c2nd cfv vn cv cF cfv c2nd cfv c2 cdiv co wceq vn cv cF
      cfv c1st cfv c1st cfv vn cv c1 caddc co cF cfv c1st cfv c1st cfv cle wbr
      vn cv c1 caddc co cF cfv c1st cfv c1st cfv vn cv c1 caddc co cF cfv c2nd
      cfv caddc co vn cv cF cfv c1st cfv c1st cfv vn cv cF cfv c2nd cfv caddc
      co cle wbr wa vn cv cF cfv c1st cfv c2nd cfv vn cv c1 caddc co cF cfv
      c1st cfv c2nd cfv cle wbr vn cv c1 caddc co cF cfv c1st cfv c2nd cfv vn
      cv c1 caddc co cF cfv c2nd cfv caddc co vn cv cF cfv c1st cfv c2nd cfv
      vn cv cF cfv c2nd cfv caddc co cle wbr wa w3a vn cn wral wa vk cv cn
      wcel rmgoursaxisy.1 adantr wph vk cv cn wcel simpr rmgoursattr simp2d
      wph vk cv cn wcel wa vk cv cF cfv c1st cfv c2nd cfv vk cv cF cfv c2nd
      cfv wph vk cv cn wcel wa vk cv cF cfv c1st cfv c1st cfv cr wcel vk cv cF
      cfv c1st cfv c2nd cfv cr wcel vk cv cF cfv c2nd cfv crp wcel wph vk cv
      cn wcel wa vn cF vk cv cW wph cn cr cr cxp crp cxp cW cin cF wf vn cv c1
      caddc co cF cfv c2nd cfv vn cv cF cfv c2nd cfv c2 cdiv co wceq vn cv cF
      cfv c1st cfv c1st cfv vn cv c1 caddc co cF cfv c1st cfv c1st cfv cle wbr
      vn cv c1 caddc co cF cfv c1st cfv c1st cfv vn cv c1 caddc co cF cfv c2nd
      cfv caddc co vn cv cF cfv c1st cfv c1st cfv vn cv cF cfv c2nd cfv caddc
      co cle wbr wa vn cv cF cfv c1st cfv c2nd cfv vn cv c1 caddc co cF cfv
      c1st cfv c2nd cfv cle wbr vn cv c1 caddc co cF cfv c1st cfv c2nd cfv vn
      cv c1 caddc co cF cfv c2nd cfv caddc co vn cv cF cfv c1st cfv c2nd cfv
      vn cv cF cfv c2nd cfv caddc co cle wbr wa w3a vn cn wral wa vk cv cn
      wcel rmgoursaxisy.1 adantr wph vk cv cn wcel simpr rmgoursattr simp2d
      wph vk cv cn wcel wa vk cv cF cfv c1st cfv c1st cfv cr wcel vk cv cF cfv
      c1st cfv c2nd cfv cr wcel vk cv cF cfv c2nd cfv crp wcel wph vk cv cn
      wcel wa vn cF vk cv cW wph cn cr cr cxp crp cxp cW cin cF wf vn cv c1
      caddc co cF cfv c2nd cfv vn cv cF cfv c2nd cfv c2 cdiv co wceq vn cv cF
      cfv c1st cfv c1st cfv vn cv c1 caddc co cF cfv c1st cfv c1st cfv cle wbr
      vn cv c1 caddc co cF cfv c1st cfv c1st cfv vn cv c1 caddc co cF cfv c2nd
      cfv caddc co vn cv cF cfv c1st cfv c1st cfv vn cv cF cfv c2nd cfv caddc
      co cle wbr wa vn cv cF cfv c1st cfv c2nd cfv vn cv c1 caddc co cF cfv
      c1st cfv c2nd cfv cle wbr vn cv c1 caddc co cF cfv c1st cfv c2nd cfv vn
      cv c1 caddc co cF cfv c2nd cfv caddc co vn cv cF cfv c1st cfv c2nd cfv
      vn cv cF cfv c2nd cfv caddc co cle wbr wa w3a vn cn wral wa vk cv cn
      wcel rmgoursaxisy.1 adantr wph vk cv cn wcel simpr rmgoursattr simp3d
      rmut039 wph vk cv cn wcel wa vk cv cF cfv c1st cfv c2nd cfv vk cv cF cfv
      c2nd cfv wph vk cv cn wcel wa vk cv cF cfv c1st cfv c1st cfv cr wcel vk
      cv cF cfv c1st cfv c2nd cfv cr wcel vk cv cF cfv c2nd cfv crp wcel wph
      vk cv cn wcel wa vn cF vk cv cW wph cn cr cr cxp crp cxp cW cin cF wf vn
      cv c1 caddc co cF cfv c2nd cfv vn cv cF cfv c2nd cfv c2 cdiv co wceq vn
      cv cF cfv c1st cfv c1st cfv vn cv c1 caddc co cF cfv c1st cfv c1st cfv
      cle wbr vn cv c1 caddc co cF cfv c1st cfv c1st cfv vn cv c1 caddc co cF
      cfv c2nd cfv caddc co vn cv cF cfv c1st cfv c1st cfv vn cv cF cfv c2nd
      cfv caddc co cle wbr wa vn cv cF cfv c1st cfv c2nd cfv vn cv c1 caddc co
      cF cfv c1st cfv c2nd cfv cle wbr vn cv c1 caddc co cF cfv c1st cfv c2nd
      cfv vn cv c1 caddc co cF cfv c2nd cfv caddc co vn cv cF cfv c1st cfv
      c2nd cfv vn cv cF cfv c2nd cfv caddc co cle wbr wa w3a vn cn wral wa vk
      cv cn wcel rmgoursaxisy.1 adantr wph vk cv cn wcel simpr rmgoursattr
      simp2d wph vk cv cn wcel wa vk cv cF cfv c1st cfv c1st cfv cr wcel vk cv
      cF cfv c1st cfv c2nd cfv cr wcel vk cv cF cfv c2nd cfv crp wcel wph vk
      cv cn wcel wa vn cF vk cv cW wph cn cr cr cxp crp cxp cW cin cF wf vn cv
      c1 caddc co cF cfv c2nd cfv vn cv cF cfv c2nd cfv c2 cdiv co wceq vn cv
      cF cfv c1st cfv c1st cfv vn cv c1 caddc co cF cfv c1st cfv c1st cfv cle
      wbr vn cv c1 caddc co cF cfv c1st cfv c1st cfv vn cv c1 caddc co cF cfv
      c2nd cfv caddc co vn cv cF cfv c1st cfv c1st cfv vn cv cF cfv c2nd cfv
      caddc co cle wbr wa vn cv cF cfv c1st cfv c2nd cfv vn cv c1 caddc co cF
      cfv c1st cfv c2nd cfv cle wbr vn cv c1 caddc co cF cfv c1st cfv c2nd cfv
      vn cv c1 caddc co cF cfv c2nd cfv caddc co vn cv cF cfv c1st cfv c2nd
      cfv vn cv cF cfv c2nd cfv caddc co cle wbr wa w3a vn cn wral wa vk cv cn
      wcel rmgoursaxisy.1 adantr wph vk cv cn wcel simpr rmgoursattr simp3d
      ltaddrpd ltled wph vk cv cn wcel wa vk cv vv cn vv cv cF cfv c1st cfv
      c2nd cfv cmpt cfv vk cv cF cfv c1st cfv c2nd cfv vk cv vv cn vv cv cF
      cfv c1st cfv c2nd cfv vv cv cF cfv c2nd cfv caddc co cmpt cfv vk cv cF
      cfv c1st cfv c2nd cfv vk cv cF cfv c2nd cfv caddc co cle wph vk cv cn
      wcel wa vk cv cn wcel vk cv vv cn vv cv cF cfv c1st cfv c2nd cfv cmpt
      cfv vk cv cF cfv c1st cfv c2nd cfv wceq wph vk cv cn wcel simpr vv vk cv
      vv cv cF cfv c1st c2nd vk cv cF cfv vv vk cv cF rmfsx038 rmws074 syl wph
      vk cv cn wcel wa vk cv cn wcel vk cv vv cn vv cv cF cfv c1st cfv c2nd
      cfv vv cv cF cfv c2nd cfv caddc co cmpt cfv vk cv cF cfv c1st cfv c2nd
      cfv vk cv cF cfv c2nd cfv caddc co wceq wph vk cv cn wcel simpr vv vk cv
      cF c2nd rmwt075 syl breq12d mpbird wph vk cv cn wcel wa vk cv vv cn vv
      cv cF cfv c1st cfv c2nd cfv cmpt cfv vk cv c1 caddc co vv cn vv cv cF
      cfv c1st cfv c2nd cfv cmpt cfv cle wbr vk cv cF cfv c1st cfv c2nd cfv vk
      cv c1 caddc co cF cfv c1st cfv c2nd cfv cle wbr wph vk cv cn wcel wa vk
      cv cF cfv c1st cfv c2nd cfv vk cv c1 caddc co cF cfv c1st cfv c2nd cfv
      cle wbr vk cv c1 caddc co cF cfv c1st cfv c2nd cfv vk cv c1 caddc co cF
      cfv c2nd cfv caddc co vk cv cF cfv c1st cfv c2nd cfv vk cv cF cfv c2nd
      cfv caddc co cle wbr wph vk cv cn wcel wa vk cv c1 caddc co cF cfv c2nd
      cfv vk cv cF cfv c2nd cfv c2 cdiv co wceq vk cv cF cfv c1st cfv c1st cfv
      vk cv c1 caddc co cF cfv c1st cfv c1st cfv cle wbr vk cv c1 caddc co cF
      cfv c1st cfv c1st cfv vk cv c1 caddc co cF cfv c2nd cfv caddc co vk cv
      cF cfv c1st cfv c1st cfv vk cv cF cfv c2nd cfv caddc co cle wbr wa vk cv
      cF cfv c1st cfv c2nd cfv vk cv c1 caddc co cF cfv c1st cfv c2nd cfv cle
      wbr vk cv c1 caddc co cF cfv c1st cfv c2nd cfv vk cv c1 caddc co cF cfv
      c2nd cfv caddc co vk cv cF cfv c1st cfv c2nd cfv vk cv cF cfv c2nd cfv
      caddc co cle wbr wa wph vk cv cn wcel wa vn cF vk cv cW wph cn cr cr cxp
      crp cxp cW cin cF wf vn cv c1 caddc co cF cfv c2nd cfv vn cv cF cfv c2nd
      cfv c2 cdiv co wceq vn cv cF cfv c1st cfv c1st cfv vn cv c1 caddc co cF
      cfv c1st cfv c1st cfv cle wbr vn cv c1 caddc co cF cfv c1st cfv c1st cfv
      vn cv c1 caddc co cF cfv c2nd cfv caddc co vn cv cF cfv c1st cfv c1st
      cfv vn cv cF cfv c2nd cfv caddc co cle wbr wa vn cv cF cfv c1st cfv c2nd
      cfv vn cv c1 caddc co cF cfv c1st cfv c2nd cfv cle wbr vn cv c1 caddc co
      cF cfv c1st cfv c2nd cfv vn cv c1 caddc co cF cfv c2nd cfv caddc co vn
      cv cF cfv c1st cfv c2nd cfv vn cv cF cfv c2nd cfv caddc co cle wbr wa
      w3a vn cn wral wa vk cv cn wcel rmgoursaxisy.1 adantr wph vk cv cn wcel
      simpr rmgoursatstep simp3d simpld wph vk cv cn wcel wa vk cv vv cn vv cv
      cF cfv c1st cfv c2nd cfv cmpt cfv vk cv cF cfv c1st cfv c2nd cfv vk cv
      c1 caddc co vv cn vv cv cF cfv c1st cfv c2nd cfv cmpt cfv vk cv c1 caddc
      co cF cfv c1st cfv c2nd cfv cle wph vk cv cn wcel wa vk cv cn wcel vk cv
      vv cn vv cv cF cfv c1st cfv c2nd cfv cmpt cfv vk cv cF cfv c1st cfv c2nd
      cfv wceq wph vk cv cn wcel simpr vv vk cv vv cv cF cfv c1st c2nd vk cv
      cF cfv vv vk cv cF rmfsx038 rmws074 syl wph vk cv cn wcel wa vk cv c1
      caddc co cn wcel vk cv c1 caddc co vv cn vv cv cF cfv c1st cfv c2nd cfv
      cmpt cfv vk cv c1 caddc co cF cfv c1st cfv c2nd cfv wceq wph vk cv cn
      wcel wa vk cv wph vk cv cn wcel simpr peano2nnd vv vk cv c1 caddc co vv
      cv cF cfv c1st c2nd vk cv c1 caddc co cF cfv vv vk cv c1 caddc co cF
      rmfsx038 rmws074 syl breq12d mpbird wph vk cv cn wcel wa vk cv c1 caddc
      co vv cn vv cv cF cfv c1st cfv c2nd cfv vv cv cF cfv c2nd cfv caddc co
      cmpt cfv vk cv vv cn vv cv cF cfv c1st cfv c2nd cfv vv cv cF cfv c2nd
      cfv caddc co cmpt cfv cle wbr vk cv c1 caddc co cF cfv c1st cfv c2nd cfv
      vk cv c1 caddc co cF cfv c2nd cfv caddc co vk cv cF cfv c1st cfv c2nd
      cfv vk cv cF cfv c2nd cfv caddc co cle wbr wph vk cv cn wcel wa vk cv cF
      cfv c1st cfv c2nd cfv vk cv c1 caddc co cF cfv c1st cfv c2nd cfv cle wbr
      vk cv c1 caddc co cF cfv c1st cfv c2nd cfv vk cv c1 caddc co cF cfv c2nd
      cfv caddc co vk cv cF cfv c1st cfv c2nd cfv vk cv cF cfv c2nd cfv caddc
      co cle wbr wph vk cv cn wcel wa vk cv c1 caddc co cF cfv c2nd cfv vk cv
      cF cfv c2nd cfv c2 cdiv co wceq vk cv cF cfv c1st cfv c1st cfv vk cv c1
      caddc co cF cfv c1st cfv c1st cfv cle wbr vk cv c1 caddc co cF cfv c1st
      cfv c1st cfv vk cv c1 caddc co cF cfv c2nd cfv caddc co vk cv cF cfv
      c1st cfv c1st cfv vk cv cF cfv c2nd cfv caddc co cle wbr wa vk cv cF cfv
      c1st cfv c2nd cfv vk cv c1 caddc co cF cfv c1st cfv c2nd cfv cle wbr vk
      cv c1 caddc co cF cfv c1st cfv c2nd cfv vk cv c1 caddc co cF cfv c2nd
      cfv caddc co vk cv cF cfv c1st cfv c2nd cfv vk cv cF cfv c2nd cfv caddc
      co cle wbr wa wph vk cv cn wcel wa vn cF vk cv cW wph cn cr cr cxp crp
      cxp cW cin cF wf vn cv c1 caddc co cF cfv c2nd cfv vn cv cF cfv c2nd cfv
      c2 cdiv co wceq vn cv cF cfv c1st cfv c1st cfv vn cv c1 caddc co cF cfv
      c1st cfv c1st cfv cle wbr vn cv c1 caddc co cF cfv c1st cfv c1st cfv vn
      cv c1 caddc co cF cfv c2nd cfv caddc co vn cv cF cfv c1st cfv c1st cfv
      vn cv cF cfv c2nd cfv caddc co cle wbr wa vn cv cF cfv c1st cfv c2nd cfv
      vn cv c1 caddc co cF cfv c1st cfv c2nd cfv cle wbr vn cv c1 caddc co cF
      cfv c1st cfv c2nd cfv vn cv c1 caddc co cF cfv c2nd cfv caddc co vn cv
      cF cfv c1st cfv c2nd cfv vn cv cF cfv c2nd cfv caddc co cle wbr wa w3a
      vn cn wral wa vk cv cn wcel rmgoursaxisy.1 adantr wph vk cv cn wcel
      simpr rmgoursatstep simp3d simprd wph vk cv cn wcel wa vk cv c1 caddc co
      vv cn vv cv cF cfv c1st cfv c2nd cfv vv cv cF cfv c2nd cfv caddc co cmpt
      cfv vk cv c1 caddc co cF cfv c1st cfv c2nd cfv vk cv c1 caddc co cF cfv
      c2nd cfv caddc co vk cv vv cn vv cv cF cfv c1st cfv c2nd cfv vv cv cF
      cfv c2nd cfv caddc co cmpt cfv vk cv cF cfv c1st cfv c2nd cfv vk cv cF
      cfv c2nd cfv caddc co cle wph vk cv cn wcel wa vk cv c1 caddc co cn wcel
      vk cv c1 caddc co vv cn vv cv cF cfv c1st cfv c2nd cfv vv cv cF cfv c2nd
      cfv caddc co cmpt cfv vk cv c1 caddc co cF cfv c1st cfv c2nd cfv vk cv
      c1 caddc co cF cfv c2nd cfv caddc co wceq wph vk cv cn wcel wa vk cv wph
      vk cv cn wcel simpr peano2nnd vv vk cv c1 caddc co cF c2nd rmwt075 syl
      wph vk cv cn wcel wa vk cv cn wcel vk cv vv cn vv cv cF cfv c1st cfv
      c2nd cfv vv cv cF cfv c2nd cfv caddc co cmpt cfv vk cv cF cfv c1st cfv
      c2nd cfv vk cv cF cfv c2nd cfv caddc co wceq wph vk cv cn wcel simpr vv
      vk cv cF c2nd rmwt075 syl breq12d mpbird rmgoursinterval va cv vl cv vv
      cn vv cv cF cfv c1st cfv c2nd cfv cmpt cfv vl cv vv cn vv cv cF cfv c1st
      cfv c2nd cfv vv cv cF cfv c2nd cfv caddc co cmpt cfv cicc co wcel vl cn
      wral va cv vl cv cF cfv c1st cfv c2nd cfv vl cv cF cfv c1st cfv c2nd cfv
      vl cv cF cfv c2nd cfv caddc co cicc co wcel vl cn wral va cr va cv vl cv
      vv cn vv cv cF cfv c1st cfv c2nd cfv cmpt cfv vl cv vv cn vv cv cF cfv
      c1st cfv c2nd cfv vv cv cF cfv c2nd cfv caddc co cmpt cfv cicc co wcel
      va cv vl cv cF cfv c1st cfv c2nd cfv vl cv cF cfv c1st cfv c2nd cfv vl
      cv cF cfv c2nd cfv caddc co cicc co wcel vl cn vl cv cn wcel vl cv vv cn
      vv cv cF cfv c1st cfv c2nd cfv cmpt cfv vl cv vv cn vv cv cF cfv c1st
      cfv c2nd cfv vv cv cF cfv c2nd cfv caddc co cmpt cfv cicc co vl cv cF
      cfv c1st cfv c2nd cfv vl cv cF cfv c1st cfv c2nd cfv vl cv cF cfv c2nd
      cfv caddc co cicc co va cv vl cv cn wcel vl cv vv cn vv cv cF cfv c1st
      cfv c2nd cfv cmpt cfv vl cv cF cfv c1st cfv c2nd cfv vl cv vv cn vv cv
      cF cfv c1st cfv c2nd cfv vv cv cF cfv c2nd cfv caddc co cmpt cfv vl cv
      cF cfv c1st cfv c2nd cfv vl cv cF cfv c2nd cfv caddc co cicc vv vl cv vv
      cv cF cfv c1st c2nd vl cv cF cfv vv vl cv cF rmfsx038 rmws074 vv vl cv
      cF c2nd rmwt075 oveq12d eleq2d ralbiia rexbii sylib $.
$}
