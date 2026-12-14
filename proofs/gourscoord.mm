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
      wa w3a vn cn cM vn cv cM wceq vn cv c1 caddc co cF cfv c2nd cfv vn cv cF
      cfv c2nd cfv c2 cdiv co wceq cM c1 caddc co cF cfv c2nd cfv cM cF cfv
      c2nd cfv c2 cdiv co wceq vn cv cF cfv c1st cfv c1st cfv vn cv c1 caddc
      co cF cfv c1st cfv c1st cfv cle wbr vn cv c1 caddc co cF cfv c1st cfv
      c1st cfv vn cv c1 caddc co cF cfv c2nd cfv caddc co vn cv cF cfv c1st
      cfv c1st cfv vn cv cF cfv c2nd cfv caddc co cle wbr wa cM cF cfv c1st
      cfv c1st cfv cM c1 caddc co cF cfv c1st cfv c1st cfv cle wbr cM c1 caddc
      co cF cfv c1st cfv c1st cfv cM c1 caddc co cF cfv c2nd cfv caddc co cM
      cF cfv c1st cfv c1st cfv cM cF cfv c2nd cfv caddc co cle wbr wa vn cv cF
      cfv c1st cfv c2nd cfv vn cv c1 caddc co cF cfv c1st cfv c2nd cfv cle wbr
      vn cv c1 caddc co cF cfv c1st cfv c2nd cfv vn cv c1 caddc co cF cfv c2nd
      cfv caddc co vn cv cF cfv c1st cfv c2nd cfv vn cv cF cfv c2nd cfv caddc
      co cle wbr wa cM cF cfv c1st cfv c2nd cfv cM c1 caddc co cF cfv c1st cfv
      c2nd cfv cle wbr cM c1 caddc co cF cfv c1st cfv c2nd cfv cM c1 caddc co
      cF cfv c2nd cfv caddc co cM cF cfv c1st cfv c2nd cfv cM cF cfv c2nd cfv
      caddc co cle wbr wa vn cv cM wceq vn cv c1 caddc co cF cfv c2nd cfv cM
      c1 caddc co cF cfv c2nd cfv vn cv cF cfv c2nd cfv c2 cdiv co cM cF cfv
      c2nd cfv c2 cdiv co vn cv cM wceq vn cv c1 caddc co cF cfv cM c1 caddc
      co cF cfv c2nd vn cv cM wceq vn cv c1 caddc co cM c1 caddc co cF vn cv
      cM wceq vn cv cM c1 caddc vn cv cM wceq id oveq1d fveq2d fveq2d vn cv cM
      wceq vn cv cF cfv c2nd cfv cM cF cfv c2nd cfv c2 cdiv vn cv cM wceq vn
      cv cF cfv cM cF cfv c2nd vn cv cM wceq vn cv cM cF vn cv cM wceq id
      fveq2d fveq2d oveq1d eqeq12d vn cv cM wceq vn cv cF cfv c1st cfv c1st
      cfv vn cv c1 caddc co cF cfv c1st cfv c1st cfv cle wbr cM cF cfv c1st
      cfv c1st cfv cM c1 caddc co cF cfv c1st cfv c1st cfv cle wbr vn cv c1
      caddc co cF cfv c1st cfv c1st cfv vn cv c1 caddc co cF cfv c2nd cfv
      caddc co vn cv cF cfv c1st cfv c1st cfv vn cv cF cfv c2nd cfv caddc co
      cle wbr cM c1 caddc co cF cfv c1st cfv c1st cfv cM c1 caddc co cF cfv
      c2nd cfv caddc co cM cF cfv c1st cfv c1st cfv cM cF cfv c2nd cfv caddc
      co cle wbr vn cv cM wceq vn cv cF cfv c1st cfv c1st cfv cM cF cfv c1st
      cfv c1st cfv vn cv c1 caddc co cF cfv c1st cfv c1st cfv cM c1 caddc co
      cF cfv c1st cfv c1st cfv cle vn cv cM wceq vn cv cF cfv c1st cfv cM cF
      cfv c1st cfv c1st vn cv cM wceq vn cv cF cfv cM cF cfv c1st vn cv cM
      wceq vn cv cM cF vn cv cM wceq id fveq2d fveq2d fveq2d vn cv cM wceq vn
      cv c1 caddc co cF cfv c1st cfv cM c1 caddc co cF cfv c1st cfv c1st vn cv
      cM wceq vn cv c1 caddc co cF cfv cM c1 caddc co cF cfv c1st vn cv cM
      wceq vn cv c1 caddc co cM c1 caddc co cF vn cv cM wceq vn cv cM c1 caddc
      vn cv cM wceq id oveq1d fveq2d fveq2d fveq2d breq12d vn cv cM wceq vn cv
      c1 caddc co cF cfv c1st cfv c1st cfv vn cv c1 caddc co cF cfv c2nd cfv
      caddc co cM c1 caddc co cF cfv c1st cfv c1st cfv cM c1 caddc co cF cfv
      c2nd cfv caddc co vn cv cF cfv c1st cfv c1st cfv vn cv cF cfv c2nd cfv
      caddc co cM cF cfv c1st cfv c1st cfv cM cF cfv c2nd cfv caddc co cle vn
      cv cM wceq vn cv c1 caddc co cF cfv c1st cfv c1st cfv cM c1 caddc co cF
      cfv c1st cfv c1st cfv vn cv c1 caddc co cF cfv c2nd cfv cM c1 caddc co
      cF cfv c2nd cfv caddc vn cv cM wceq vn cv c1 caddc co cF cfv c1st cfv cM
      c1 caddc co cF cfv c1st cfv c1st vn cv cM wceq vn cv c1 caddc co cF cfv
      cM c1 caddc co cF cfv c1st vn cv cM wceq vn cv c1 caddc co cM c1 caddc
      co cF vn cv cM wceq vn cv cM c1 caddc vn cv cM wceq id oveq1d fveq2d
      fveq2d fveq2d vn cv cM wceq vn cv c1 caddc co cF cfv cM c1 caddc co cF
      cfv c2nd vn cv cM wceq vn cv c1 caddc co cM c1 caddc co cF vn cv cM wceq
      vn cv cM c1 caddc vn cv cM wceq id oveq1d fveq2d fveq2d oveq12d vn cv cM
      wceq vn cv cF cfv c1st cfv c1st cfv cM cF cfv c1st cfv c1st cfv vn cv cF
      cfv c2nd cfv cM cF cfv c2nd cfv caddc vn cv cM wceq vn cv cF cfv c1st
      cfv cM cF cfv c1st cfv c1st vn cv cM wceq vn cv cF cfv cM cF cfv c1st vn
      cv cM wceq vn cv cM cF vn cv cM wceq id fveq2d fveq2d fveq2d vn cv cM
      wceq vn cv cF cfv cM cF cfv c2nd vn cv cM wceq vn cv cM cF vn cv cM wceq
      id fveq2d fveq2d oveq12d breq12d anbi12d vn cv cM wceq vn cv cF cfv c1st
      cfv c2nd cfv vn cv c1 caddc co cF cfv c1st cfv c2nd cfv cle wbr cM cF
      cfv c1st cfv c2nd cfv cM c1 caddc co cF cfv c1st cfv c2nd cfv cle wbr vn
      cv c1 caddc co cF cfv c1st cfv c2nd cfv vn cv c1 caddc co cF cfv c2nd
      cfv caddc co vn cv cF cfv c1st cfv c2nd cfv vn cv cF cfv c2nd cfv caddc
      co cle wbr cM c1 caddc co cF cfv c1st cfv c2nd cfv cM c1 caddc co cF cfv
      c2nd cfv caddc co cM cF cfv c1st cfv c2nd cfv cM cF cfv c2nd cfv caddc
      co cle wbr vn cv cM wceq vn cv cF cfv c1st cfv c2nd cfv cM cF cfv c1st
      cfv c2nd cfv vn cv c1 caddc co cF cfv c1st cfv c2nd cfv cM c1 caddc co
      cF cfv c1st cfv c2nd cfv cle vn cv cM wceq vn cv cF cfv c1st cfv cM cF
      cfv c1st cfv c2nd vn cv cM wceq vn cv cF cfv cM cF cfv c1st vn cv cM
      wceq vn cv cM cF vn cv cM wceq id fveq2d fveq2d fveq2d vn cv cM wceq vn
      cv c1 caddc co cF cfv c1st cfv cM c1 caddc co cF cfv c1st cfv c2nd vn cv
      cM wceq vn cv c1 caddc co cF cfv cM c1 caddc co cF cfv c1st vn cv cM
      wceq vn cv c1 caddc co cM c1 caddc co cF vn cv cM wceq vn cv cM c1 caddc
      vn cv cM wceq id oveq1d fveq2d fveq2d fveq2d breq12d vn cv cM wceq vn cv
      c1 caddc co cF cfv c1st cfv c2nd cfv vn cv c1 caddc co cF cfv c2nd cfv
      caddc co cM c1 caddc co cF cfv c1st cfv c2nd cfv cM c1 caddc co cF cfv
      c2nd cfv caddc co vn cv cF cfv c1st cfv c2nd cfv vn cv cF cfv c2nd cfv
      caddc co cM cF cfv c1st cfv c2nd cfv cM cF cfv c2nd cfv caddc co cle vn
      cv cM wceq vn cv c1 caddc co cF cfv c1st cfv c2nd cfv cM c1 caddc co cF
      cfv c1st cfv c2nd cfv vn cv c1 caddc co cF cfv c2nd cfv cM c1 caddc co
      cF cfv c2nd cfv caddc vn cv cM wceq vn cv c1 caddc co cF cfv c1st cfv cM
      c1 caddc co cF cfv c1st cfv c2nd vn cv cM wceq vn cv c1 caddc co cF cfv
      cM c1 caddc co cF cfv c1st vn cv cM wceq vn cv c1 caddc co cM c1 caddc
      co cF vn cv cM wceq vn cv cM c1 caddc vn cv cM wceq id oveq1d fveq2d
      fveq2d fveq2d vn cv cM wceq vn cv c1 caddc co cF cfv cM c1 caddc co cF
      cfv c2nd vn cv cM wceq vn cv c1 caddc co cM c1 caddc co cF vn cv cM wceq
      vn cv cM c1 caddc vn cv cM wceq id oveq1d fveq2d fveq2d oveq12d vn cv cM
      wceq vn cv cF cfv c1st cfv c2nd cfv cM cF cfv c1st cfv c2nd cfv vn cv cF
      cfv c2nd cfv cM cF cfv c2nd cfv caddc vn cv cM wceq vn cv cF cfv c1st
      cfv cM cF cfv c1st cfv c2nd vn cv cM wceq vn cv cF cfv cM cF cfv c1st vn
      cv cM wceq vn cv cM cF vn cv cM wceq id fveq2d fveq2d fveq2d vn cv cM
      wceq vn cv cF cfv cM cF cfv c2nd vn cv cM wceq vn cv cM cF vn cv cM wceq
      id fveq2d fveq2d oveq12d breq12d anbi12d 3anbi123d wph cn cr cr cxp crp
      cxp cW cin cF wf vn cv c1 caddc co cF cfv c2nd cfv vn cv cF cfv c2nd cfv
      c2 cdiv co wceq vn cv cF cfv c1st cfv c1st cfv vn cv c1 caddc co cF cfv
      c1st cfv c1st cfv cle wbr vn cv c1 caddc co cF cfv c1st cfv c1st cfv vn
      cv c1 caddc co cF cfv c2nd cfv caddc co vn cv cF cfv c1st cfv c1st cfv
      vn cv cF cfv c2nd cfv caddc co cle wbr wa vn cv cF cfv c1st cfv c2nd cfv
      vn cv c1 caddc co cF cfv c1st cfv c2nd cfv cle wbr vn cv c1 caddc co cF
      cfv c1st cfv c2nd cfv vn cv c1 caddc co cF cfv c2nd cfv caddc co vn cv
      cF cfv c1st cfv c2nd cfv vn cv cF cfv c2nd cfv caddc co cle wbr wa w3a
      vn cn wral rmgoursatstep.1 simprd rmgoursatstep.2 rspcdva $.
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
      cv cn wcel simpr peano2nnd vv vk cv c1 caddc co vv cv cF cfv c2nd cfv vk
      cv c1 caddc co cF cfv c2nd cfv cn vv cn vv cv cF cfv c2nd cfv cmpt vv cv
      vk cv c1 caddc co wceq vv cv cF cfv vk cv c1 caddc co cF cfv c2nd vv cv
      vk cv c1 caddc co wceq vv cv vk cv c1 caddc co cF vv cv vk cv c1 caddc
      co wceq id fveq2d fveq2d vv cn vv cv cF cfv c2nd cfv cmpt eqid vk cv c1
      caddc co cF cfv c2nd fvex fvmpt syl wph vk cv cn wcel wa vk cv c1 caddc
      co cF cfv c2nd cfv vk cv cF cfv c2nd cfv c2 cdiv co wceq vk cv cF cfv
      c1st cfv c1st cfv vk cv c1 caddc co cF cfv c1st cfv c1st cfv cle wbr vk
      cv c1 caddc co cF cfv c1st cfv c1st cfv vk cv c1 caddc co cF cfv c2nd
      cfv caddc co vk cv cF cfv c1st cfv c1st cfv vk cv cF cfv c2nd cfv caddc
      co cle wbr wa vk cv cF cfv c1st cfv c2nd cfv vk cv c1 caddc co cF cfv
      c1st cfv c2nd cfv cle wbr vk cv c1 caddc co cF cfv c1st cfv c2nd cfv vk
      cv c1 caddc co cF cfv c2nd cfv caddc co vk cv cF cfv c1st cfv c2nd cfv
      vk cv cF cfv c2nd cfv caddc co cle wbr wa wph vk cv cn wcel wa vn cF vk
      cv cW wph cn cr cr cxp crp cxp cW cin cF wf vn cv c1 caddc co cF cfv
      c2nd cfv vn cv cF cfv c2nd cfv c2 cdiv co wceq vn cv cF cfv c1st cfv
      c1st cfv vn cv c1 caddc co cF cfv c1st cfv c1st cfv cle wbr vn cv c1
      caddc co cF cfv c1st cfv c1st cfv vn cv c1 caddc co cF cfv c2nd cfv
      caddc co vn cv cF cfv c1st cfv c1st cfv vn cv cF cfv c2nd cfv caddc co
      cle wbr wa vn cv cF cfv c1st cfv c2nd cfv vn cv c1 caddc co cF cfv c1st
      cfv c2nd cfv cle wbr vn cv c1 caddc co cF cfv c1st cfv c2nd cfv vn cv c1
      caddc co cF cfv c2nd cfv caddc co vn cv cF cfv c1st cfv c2nd cfv vn cv
      cF cfv c2nd cfv caddc co cle wbr wa w3a vn cn wral wa vk cv cn wcel
      rmgourslength.1 adantr wph vk cv cn wcel simpr rmgoursatstep simp1d
      eqtrd wph vk cv cn wcel wa vk cv vv cn vv cv cF cfv c2nd cfv cmpt cfv vk
      cv cF cfv c2nd cfv c2 cdiv wph vk cv cn wcel wa vk cv cn wcel vk cv vv
      cn vv cv cF cfv c2nd cfv cmpt cfv vk cv cF cfv c2nd cfv wceq wph vk cv
      cn wcel simpr vv vk cv vv cv cF cfv c2nd cfv vk cv cF cfv c2nd cfv cn vv
      cn vv cv cF cfv c2nd cfv cmpt vv cv vk cv wceq vv cv cF cfv vk cv cF cfv
      c2nd vv cv vk cv wceq vv cv vk cv cF vv cv vk cv wceq id fveq2d fveq2d
      vv cn vv cv cF cfv c2nd cfv cmpt eqid vk cv cF cfv c2nd fvex fvmpt syl
      oveq1d eqtr4d ralrimiva rmgourslength.2 rmgoursshort vk cv vv cn vv cv
      cF cfv c2nd cfv cmpt cfv cE clt wbr vl cv vv cn vv cv cF cfv c2nd cfv
      cmpt cfv cE clt wbr vk vl cn vk cv vl cv wceq vk cv vv cn vv cv cF cfv
      c2nd cfv cmpt cfv vl cv vv cn vv cv cF cfv c2nd cfv cmpt cfv cE clt vk
      cv vl cv wceq vk cv vl cv vv cn vv cv cF cfv c2nd cfv cmpt vk cv vl cv
      wceq id fveq2d breq1d cbvrexv sylib wph vl cv vv cn vv cv cF cfv c2nd
      cfv cmpt cfv cE clt wbr vl cv cF cfv c2nd cfv cE clt wbr vl cn wph vl cv
      cn wcel wa vl cv cn wcel vl cv vv cn vv cv cF cfv c2nd cfv cmpt cfv cE
      clt wbr vl cv cF cfv c2nd cfv cE clt wbr wb wph vl cv cn wcel simpr vl
      cv cn wcel vl cv vv cn vv cv cF cfv c2nd cfv cmpt cfv vl cv cF cfv c2nd
      cfv cE clt vv vl cv vv cv cF cfv c2nd cfv vl cv cF cfv c2nd cfv cn vv cn
      vv cv cF cfv c2nd cfv cmpt vv cv vl cv wceq vv cv cF cfv vl cv cF cfv
      c2nd vv cv vl cv wceq vv cv vl cv cF vv cv vl cv wceq id fveq2d fveq2d
      vv cn vv cv cF cfv c2nd cfv cmpt eqid vl cv cF cfv c2nd fvex fvmpt
      breq1d syl rexbidva mpbid $.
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
      c1st cfv c1st cfv vk cv cF cfv c1st cfv c1st cfv cn vv cn vv cv cF cfv
      c1st cfv c1st cfv cmpt vv cv vk cv wceq vv cv cF cfv c1st cfv vk cv cF
      cfv c1st cfv c1st vv cv vk cv wceq vv cv cF cfv vk cv cF cfv c1st vv cv
      vk cv wceq vv cv vk cv cF vv cv vk cv wceq id fveq2d fveq2d fveq2d vv cn
      vv cv cF cfv c1st cfv c1st cfv cmpt eqid vk cv cF cfv c1st cfv c1st fvex
      fvmpt syl wph vk cv cn wcel wa vk cv cF cfv c1st cfv c1st cfv cr wcel vk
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
      simp1d eqeltrd wph vk cv cn wcel wa vk cv vv cn vv cv cF cfv c1st cfv
      c1st cfv vv cv cF cfv c2nd cfv caddc co cmpt cfv vk cv cF cfv c1st cfv
      c1st cfv vk cv cF cfv c2nd cfv caddc co cr wph vk cv cn wcel wa vk cv cn
      wcel vk cv vv cn vv cv cF cfv c1st cfv c1st cfv vv cv cF cfv c2nd cfv
      caddc co cmpt cfv vk cv cF cfv c1st cfv c1st cfv vk cv cF cfv c2nd cfv
      caddc co wceq wph vk cv cn wcel simpr vv vk cv vv cv cF cfv c1st cfv
      c1st cfv vv cv cF cfv c2nd cfv caddc co vk cv cF cfv c1st cfv c1st cfv
      vk cv cF cfv c2nd cfv caddc co cn vv cn vv cv cF cfv c1st cfv c1st cfv
      vv cv cF cfv c2nd cfv caddc co cmpt vv cv vk cv wceq vv cv cF cfv c1st
      cfv c1st cfv vk cv cF cfv c1st cfv c1st cfv vv cv cF cfv c2nd cfv vk cv
      cF cfv c2nd cfv caddc vv cv vk cv wceq vv cv cF cfv c1st cfv vk cv cF
      cfv c1st cfv c1st vv cv vk cv wceq vv cv cF cfv vk cv cF cfv c1st vv cv
      vk cv wceq vv cv vk cv cF vv cv vk cv wceq id fveq2d fveq2d fveq2d vv cv
      vk cv wceq vv cv cF cfv vk cv cF cfv c2nd vv cv vk cv wceq vv cv vk cv
      cF vv cv vk cv wceq id fveq2d fveq2d oveq12d vv cn vv cv cF cfv c1st cfv
      c1st cfv vv cv cF cfv c2nd cfv caddc co cmpt eqid vk cv cF cfv c1st cfv
      c1st cfv vk cv cF cfv c2nd cfv caddc ovex fvmpt syl wph vk cv cn wcel wa
      vk cv cF cfv c1st cfv c1st cfv vk cv cF cfv c2nd cfv wph vk cv cn wcel
      wa vk cv cF cfv c1st cfv c1st cfv cr wcel vk cv cF cfv c1st cfv c2nd cfv
      cr wcel vk cv cF cfv c2nd cfv crp wcel wph vk cv cn wcel wa vn cF vk cv
      cW wph cn cr cr cxp crp cxp cW cin cF wf vn cv c1 caddc co cF cfv c2nd
      cfv vn cv cF cfv c2nd cfv c2 cdiv co wceq vn cv cF cfv c1st cfv c1st cfv
      vn cv c1 caddc co cF cfv c1st cfv c1st cfv cle wbr vn cv c1 caddc co cF
      cfv c1st cfv c1st cfv vn cv c1 caddc co cF cfv c2nd cfv caddc co vn cv
      cF cfv c1st cfv c1st cfv vn cv cF cfv c2nd cfv caddc co cle wbr wa vn cv
      cF cfv c1st cfv c2nd cfv vn cv c1 caddc co cF cfv c1st cfv c2nd cfv cle
      wbr vn cv c1 caddc co cF cfv c1st cfv c2nd cfv vn cv c1 caddc co cF cfv
      c2nd cfv caddc co vn cv cF cfv c1st cfv c2nd cfv vn cv cF cfv c2nd cfv
      caddc co cle wbr wa w3a vn cn wral wa vk cv cn wcel rmgoursaxisx.1
      adantr wph vk cv cn wcel simpr rmgoursattr simp1d wph vk cv cn wcel wa
      vk cv cF cfv c2nd cfv wph vk cv cn wcel wa vk cv cF cfv c1st cfv c1st
      cfv cr wcel vk cv cF cfv c1st cfv c2nd cfv cr wcel vk cv cF cfv c2nd cfv
      crp wcel wph vk cv cn wcel wa vn cF vk cv cW wph cn cr cr cxp crp cxp cW
      cin cF wf vn cv c1 caddc co cF cfv c2nd cfv vn cv cF cfv c2nd cfv c2
      cdiv co wceq vn cv cF cfv c1st cfv c1st cfv vn cv c1 caddc co cF cfv
      c1st cfv c1st cfv cle wbr vn cv c1 caddc co cF cfv c1st cfv c1st cfv vn
      cv c1 caddc co cF cfv c2nd cfv caddc co vn cv cF cfv c1st cfv c1st cfv
      vn cv cF cfv c2nd cfv caddc co cle wbr wa vn cv cF cfv c1st cfv c2nd cfv
      vn cv c1 caddc co cF cfv c1st cfv c2nd cfv cle wbr vn cv c1 caddc co cF
      cfv c1st cfv c2nd cfv vn cv c1 caddc co cF cfv c2nd cfv caddc co vn cv
      cF cfv c1st cfv c2nd cfv vn cv cF cfv c2nd cfv caddc co cle wbr wa w3a
      vn cn wral wa vk cv cn wcel rmgoursaxisx.1 adantr wph vk cv cn wcel
      simpr rmgoursattr simp3d rpred readdcld eqeltrd wph vk cv cn wcel wa vk
      cv vv cn vv cv cF cfv c1st cfv c1st cfv cmpt cfv vk cv vv cn vv cv cF
      cfv c1st cfv c1st cfv vv cv cF cfv c2nd cfv caddc co cmpt cfv cle wbr vk
      cv cF cfv c1st cfv c1st cfv vk cv cF cfv c1st cfv c1st cfv vk cv cF cfv
      c2nd cfv caddc co cle wbr wph vk cv cn wcel wa vk cv cF cfv c1st cfv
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
      wph vk cv cn wcel wa vk cv cF cfv c2nd cfv wph vk cv cn wcel wa vk cv cF
      cfv c1st cfv c1st cfv cr wcel vk cv cF cfv c1st cfv c2nd cfv cr wcel vk
      cv cF cfv c2nd cfv crp wcel wph vk cv cn wcel wa vn cF vk cv cW wph cn
      cr cr cxp crp cxp cW cin cF wf vn cv c1 caddc co cF cfv c2nd cfv vn cv
      cF cfv c2nd cfv c2 cdiv co wceq vn cv cF cfv c1st cfv c1st cfv vn cv c1
      caddc co cF cfv c1st cfv c1st cfv cle wbr vn cv c1 caddc co cF cfv c1st
      cfv c1st cfv vn cv c1 caddc co cF cfv c2nd cfv caddc co vn cv cF cfv
      c1st cfv c1st cfv vn cv cF cfv c2nd cfv caddc co cle wbr wa vn cv cF cfv
      c1st cfv c2nd cfv vn cv c1 caddc co cF cfv c1st cfv c2nd cfv cle wbr vn
      cv c1 caddc co cF cfv c1st cfv c2nd cfv vn cv c1 caddc co cF cfv c2nd
      cfv caddc co vn cv cF cfv c1st cfv c2nd cfv vn cv cF cfv c2nd cfv caddc
      co cle wbr wa w3a vn cn wral wa vk cv cn wcel rmgoursaxisx.1 adantr wph
      vk cv cn wcel simpr rmgoursattr simp3d rpred readdcld wph vk cv cn wcel
      wa vk cv cF cfv c1st cfv c1st cfv vk cv cF cfv c2nd cfv wph vk cv cn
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
      rmgoursaxisx.1 adantr wph vk cv cn wcel simpr rmgoursattr simp1d wph vk
      cv cn wcel wa vk cv cF cfv c1st cfv c1st cfv cr wcel vk cv cF cfv c1st
      cfv c2nd cfv cr wcel vk cv cF cfv c2nd cfv crp wcel wph vk cv cn wcel wa
      vn cF vk cv cW wph cn cr cr cxp crp cxp cW cin cF wf vn cv c1 caddc co
      cF cfv c2nd cfv vn cv cF cfv c2nd cfv c2 cdiv co wceq vn cv cF cfv c1st
      cfv c1st cfv vn cv c1 caddc co cF cfv c1st cfv c1st cfv cle wbr vn cv c1
      caddc co cF cfv c1st cfv c1st cfv vn cv c1 caddc co cF cfv c2nd cfv
      caddc co vn cv cF cfv c1st cfv c1st cfv vn cv cF cfv c2nd cfv caddc co
      cle wbr wa vn cv cF cfv c1st cfv c2nd cfv vn cv c1 caddc co cF cfv c1st
      cfv c2nd cfv cle wbr vn cv c1 caddc co cF cfv c1st cfv c2nd cfv vn cv c1
      caddc co cF cfv c2nd cfv caddc co vn cv cF cfv c1st cfv c2nd cfv vn cv
      cF cfv c2nd cfv caddc co cle wbr wa w3a vn cn wral wa vk cv cn wcel
      rmgoursaxisx.1 adantr wph vk cv cn wcel simpr rmgoursattr simp3d
      ltaddrpd ltled wph vk cv cn wcel wa vk cv vv cn vv cv cF cfv c1st cfv
      c1st cfv cmpt cfv vk cv cF cfv c1st cfv c1st cfv vk cv vv cn vv cv cF
      cfv c1st cfv c1st cfv vv cv cF cfv c2nd cfv caddc co cmpt cfv vk cv cF
      cfv c1st cfv c1st cfv vk cv cF cfv c2nd cfv caddc co cle wph vk cv cn
      wcel wa vk cv cn wcel vk cv vv cn vv cv cF cfv c1st cfv c1st cfv cmpt
      cfv vk cv cF cfv c1st cfv c1st cfv wceq wph vk cv cn wcel simpr vv vk cv
      vv cv cF cfv c1st cfv c1st cfv vk cv cF cfv c1st cfv c1st cfv cn vv cn
      vv cv cF cfv c1st cfv c1st cfv cmpt vv cv vk cv wceq vv cv cF cfv c1st
      cfv vk cv cF cfv c1st cfv c1st vv cv vk cv wceq vv cv cF cfv vk cv cF
      cfv c1st vv cv vk cv wceq vv cv vk cv cF vv cv vk cv wceq id fveq2d
      fveq2d fveq2d vv cn vv cv cF cfv c1st cfv c1st cfv cmpt eqid vk cv cF
      cfv c1st cfv c1st fvex fvmpt syl wph vk cv cn wcel wa vk cv cn wcel vk
      cv vv cn vv cv cF cfv c1st cfv c1st cfv vv cv cF cfv c2nd cfv caddc co
      cmpt cfv vk cv cF cfv c1st cfv c1st cfv vk cv cF cfv c2nd cfv caddc co
      wceq wph vk cv cn wcel simpr vv vk cv vv cv cF cfv c1st cfv c1st cfv vv
      cv cF cfv c2nd cfv caddc co vk cv cF cfv c1st cfv c1st cfv vk cv cF cfv
      c2nd cfv caddc co cn vv cn vv cv cF cfv c1st cfv c1st cfv vv cv cF cfv
      c2nd cfv caddc co cmpt vv cv vk cv wceq vv cv cF cfv c1st cfv c1st cfv
      vk cv cF cfv c1st cfv c1st cfv vv cv cF cfv c2nd cfv vk cv cF cfv c2nd
      cfv caddc vv cv vk cv wceq vv cv cF cfv c1st cfv vk cv cF cfv c1st cfv
      c1st vv cv vk cv wceq vv cv cF cfv vk cv cF cfv c1st vv cv vk cv wceq vv
      cv vk cv cF vv cv vk cv wceq id fveq2d fveq2d fveq2d vv cv vk cv wceq vv
      cv cF cfv vk cv cF cfv c2nd vv cv vk cv wceq vv cv vk cv cF vv cv vk cv
      wceq id fveq2d fveq2d oveq12d vv cn vv cv cF cfv c1st cfv c1st cfv vv cv
      cF cfv c2nd cfv caddc co cmpt eqid vk cv cF cfv c1st cfv c1st cfv vk cv
      cF cfv c2nd cfv caddc ovex fvmpt syl breq12d mpbird wph vk cv cn wcel wa
      vk cv vv cn vv cv cF cfv c1st cfv c1st cfv cmpt cfv vk cv c1 caddc co vv
      cn vv cv cF cfv c1st cfv c1st cfv cmpt cfv cle wbr vk cv cF cfv c1st cfv
      c1st cfv vk cv c1 caddc co cF cfv c1st cfv c1st cfv cle wbr wph vk cv cn
      wcel wa vk cv cF cfv c1st cfv c1st cfv vk cv c1 caddc co cF cfv c1st cfv
      c1st cfv cle wbr vk cv c1 caddc co cF cfv c1st cfv c1st cfv vk cv c1
      caddc co cF cfv c2nd cfv caddc co vk cv cF cfv c1st cfv c1st cfv vk cv
      cF cfv c2nd cfv caddc co cle wbr wph vk cv cn wcel wa vk cv c1 caddc co
      cF cfv c2nd cfv vk cv cF cfv c2nd cfv c2 cdiv co wceq vk cv cF cfv c1st
      cfv c1st cfv vk cv c1 caddc co cF cfv c1st cfv c1st cfv cle wbr vk cv c1
      caddc co cF cfv c1st cfv c1st cfv vk cv c1 caddc co cF cfv c2nd cfv
      caddc co vk cv cF cfv c1st cfv c1st cfv vk cv cF cfv c2nd cfv caddc co
      cle wbr wa vk cv cF cfv c1st cfv c2nd cfv vk cv c1 caddc co cF cfv c1st
      cfv c2nd cfv cle wbr vk cv c1 caddc co cF cfv c1st cfv c2nd cfv vk cv c1
      caddc co cF cfv c2nd cfv caddc co vk cv cF cfv c1st cfv c2nd cfv vk cv
      cF cfv c2nd cfv caddc co cle wbr wa wph vk cv cn wcel wa vn cF vk cv cW
      wph cn cr cr cxp crp cxp cW cin cF wf vn cv c1 caddc co cF cfv c2nd cfv
      vn cv cF cfv c2nd cfv c2 cdiv co wceq vn cv cF cfv c1st cfv c1st cfv vn
      cv c1 caddc co cF cfv c1st cfv c1st cfv cle wbr vn cv c1 caddc co cF cfv
      c1st cfv c1st cfv vn cv c1 caddc co cF cfv c2nd cfv caddc co vn cv cF
      cfv c1st cfv c1st cfv vn cv cF cfv c2nd cfv caddc co cle wbr wa vn cv cF
      cfv c1st cfv c2nd cfv vn cv c1 caddc co cF cfv c1st cfv c2nd cfv cle wbr
      vn cv c1 caddc co cF cfv c1st cfv c2nd cfv vn cv c1 caddc co cF cfv c2nd
      cfv caddc co vn cv cF cfv c1st cfv c2nd cfv vn cv cF cfv c2nd cfv caddc
      co cle wbr wa w3a vn cn wral wa vk cv cn wcel rmgoursaxisx.1 adantr wph
      vk cv cn wcel simpr rmgoursatstep simp2d simpld wph vk cv cn wcel wa vk
      cv vv cn vv cv cF cfv c1st cfv c1st cfv cmpt cfv vk cv cF cfv c1st cfv
      c1st cfv vk cv c1 caddc co vv cn vv cv cF cfv c1st cfv c1st cfv cmpt cfv
      vk cv c1 caddc co cF cfv c1st cfv c1st cfv cle wph vk cv cn wcel wa vk
      cv cn wcel vk cv vv cn vv cv cF cfv c1st cfv c1st cfv cmpt cfv vk cv cF
      cfv c1st cfv c1st cfv wceq wph vk cv cn wcel simpr vv vk cv vv cv cF cfv
      c1st cfv c1st cfv vk cv cF cfv c1st cfv c1st cfv cn vv cn vv cv cF cfv
      c1st cfv c1st cfv cmpt vv cv vk cv wceq vv cv cF cfv c1st cfv vk cv cF
      cfv c1st cfv c1st vv cv vk cv wceq vv cv cF cfv vk cv cF cfv c1st vv cv
      vk cv wceq vv cv vk cv cF vv cv vk cv wceq id fveq2d fveq2d fveq2d vv cn
      vv cv cF cfv c1st cfv c1st cfv cmpt eqid vk cv cF cfv c1st cfv c1st fvex
      fvmpt syl wph vk cv cn wcel wa vk cv c1 caddc co cn wcel vk cv c1 caddc
      co vv cn vv cv cF cfv c1st cfv c1st cfv cmpt cfv vk cv c1 caddc co cF
      cfv c1st cfv c1st cfv wceq wph vk cv cn wcel wa vk cv wph vk cv cn wcel
      simpr peano2nnd vv vk cv c1 caddc co vv cv cF cfv c1st cfv c1st cfv vk
      cv c1 caddc co cF cfv c1st cfv c1st cfv cn vv cn vv cv cF cfv c1st cfv
      c1st cfv cmpt vv cv vk cv c1 caddc co wceq vv cv cF cfv c1st cfv vk cv
      c1 caddc co cF cfv c1st cfv c1st vv cv vk cv c1 caddc co wceq vv cv cF
      cfv vk cv c1 caddc co cF cfv c1st vv cv vk cv c1 caddc co wceq vv cv vk
      cv c1 caddc co cF vv cv vk cv c1 caddc co wceq id fveq2d fveq2d fveq2d
      vv cn vv cv cF cfv c1st cfv c1st cfv cmpt eqid vk cv c1 caddc co cF cfv
      c1st cfv c1st fvex fvmpt syl breq12d mpbird wph vk cv cn wcel wa vk cv
      c1 caddc co vv cn vv cv cF cfv c1st cfv c1st cfv vv cv cF cfv c2nd cfv
      caddc co cmpt cfv vk cv vv cn vv cv cF cfv c1st cfv c1st cfv vv cv cF
      cfv c2nd cfv caddc co cmpt cfv cle wbr vk cv c1 caddc co cF cfv c1st cfv
      c1st cfv vk cv c1 caddc co cF cfv c2nd cfv caddc co vk cv cF cfv c1st
      cfv c1st cfv vk cv cF cfv c2nd cfv caddc co cle wbr wph vk cv cn wcel wa
      vk cv cF cfv c1st cfv c1st cfv vk cv c1 caddc co cF cfv c1st cfv c1st
      cfv cle wbr vk cv c1 caddc co cF cfv c1st cfv c1st cfv vk cv c1 caddc co
      cF cfv c2nd cfv caddc co vk cv cF cfv c1st cfv c1st cfv vk cv cF cfv
      c2nd cfv caddc co cle wbr wph vk cv cn wcel wa vk cv c1 caddc co cF cfv
      c2nd cfv vk cv cF cfv c2nd cfv c2 cdiv co wceq vk cv cF cfv c1st cfv
      c1st cfv vk cv c1 caddc co cF cfv c1st cfv c1st cfv cle wbr vk cv c1
      caddc co cF cfv c1st cfv c1st cfv vk cv c1 caddc co cF cfv c2nd cfv
      caddc co vk cv cF cfv c1st cfv c1st cfv vk cv cF cfv c2nd cfv caddc co
      cle wbr wa vk cv cF cfv c1st cfv c2nd cfv vk cv c1 caddc co cF cfv c1st
      cfv c2nd cfv cle wbr vk cv c1 caddc co cF cfv c1st cfv c2nd cfv vk cv c1
      caddc co cF cfv c2nd cfv caddc co vk cv cF cfv c1st cfv c2nd cfv vk cv
      cF cfv c2nd cfv caddc co cle wbr wa wph vk cv cn wcel wa vn cF vk cv cW
      wph cn cr cr cxp crp cxp cW cin cF wf vn cv c1 caddc co cF cfv c2nd cfv
      vn cv cF cfv c2nd cfv c2 cdiv co wceq vn cv cF cfv c1st cfv c1st cfv vn
      cv c1 caddc co cF cfv c1st cfv c1st cfv cle wbr vn cv c1 caddc co cF cfv
      c1st cfv c1st cfv vn cv c1 caddc co cF cfv c2nd cfv caddc co vn cv cF
      cfv c1st cfv c1st cfv vn cv cF cfv c2nd cfv caddc co cle wbr wa vn cv cF
      cfv c1st cfv c2nd cfv vn cv c1 caddc co cF cfv c1st cfv c2nd cfv cle wbr
      vn cv c1 caddc co cF cfv c1st cfv c2nd cfv vn cv c1 caddc co cF cfv c2nd
      cfv caddc co vn cv cF cfv c1st cfv c2nd cfv vn cv cF cfv c2nd cfv caddc
      co cle wbr wa w3a vn cn wral wa vk cv cn wcel rmgoursaxisx.1 adantr wph
      vk cv cn wcel simpr rmgoursatstep simp2d simprd wph vk cv cn wcel wa vk
      cv c1 caddc co vv cn vv cv cF cfv c1st cfv c1st cfv vv cv cF cfv c2nd
      cfv caddc co cmpt cfv vk cv c1 caddc co cF cfv c1st cfv c1st cfv vk cv
      c1 caddc co cF cfv c2nd cfv caddc co vk cv vv cn vv cv cF cfv c1st cfv
      c1st cfv vv cv cF cfv c2nd cfv caddc co cmpt cfv vk cv cF cfv c1st cfv
      c1st cfv vk cv cF cfv c2nd cfv caddc co cle wph vk cv cn wcel wa vk cv
      c1 caddc co cn wcel vk cv c1 caddc co vv cn vv cv cF cfv c1st cfv c1st
      cfv vv cv cF cfv c2nd cfv caddc co cmpt cfv vk cv c1 caddc co cF cfv
      c1st cfv c1st cfv vk cv c1 caddc co cF cfv c2nd cfv caddc co wceq wph vk
      cv cn wcel wa vk cv wph vk cv cn wcel simpr peano2nnd vv vk cv c1 caddc
      co vv cv cF cfv c1st cfv c1st cfv vv cv cF cfv c2nd cfv caddc co vk cv
      c1 caddc co cF cfv c1st cfv c1st cfv vk cv c1 caddc co cF cfv c2nd cfv
      caddc co cn vv cn vv cv cF cfv c1st cfv c1st cfv vv cv cF cfv c2nd cfv
      caddc co cmpt vv cv vk cv c1 caddc co wceq vv cv cF cfv c1st cfv c1st
      cfv vk cv c1 caddc co cF cfv c1st cfv c1st cfv vv cv cF cfv c2nd cfv vk
      cv c1 caddc co cF cfv c2nd cfv caddc vv cv vk cv c1 caddc co wceq vv cv
      cF cfv c1st cfv vk cv c1 caddc co cF cfv c1st cfv c1st vv cv vk cv c1
      caddc co wceq vv cv cF cfv vk cv c1 caddc co cF cfv c1st vv cv vk cv c1
      caddc co wceq vv cv vk cv c1 caddc co cF vv cv vk cv c1 caddc co wceq id
      fveq2d fveq2d fveq2d vv cv vk cv c1 caddc co wceq vv cv cF cfv vk cv c1
      caddc co cF cfv c2nd vv cv vk cv c1 caddc co wceq vv cv vk cv c1 caddc
      co cF vv cv vk cv c1 caddc co wceq id fveq2d fveq2d oveq12d vv cn vv cv
      cF cfv c1st cfv c1st cfv vv cv cF cfv c2nd cfv caddc co cmpt eqid vk cv
      c1 caddc co cF cfv c1st cfv c1st cfv vk cv c1 caddc co cF cfv c2nd cfv
      caddc ovex fvmpt syl wph vk cv cn wcel wa vk cv cn wcel vk cv vv cn vv
      cv cF cfv c1st cfv c1st cfv vv cv cF cfv c2nd cfv caddc co cmpt cfv vk
      cv cF cfv c1st cfv c1st cfv vk cv cF cfv c2nd cfv caddc co wceq wph vk
      cv cn wcel simpr vv vk cv vv cv cF cfv c1st cfv c1st cfv vv cv cF cfv
      c2nd cfv caddc co vk cv cF cfv c1st cfv c1st cfv vk cv cF cfv c2nd cfv
      caddc co cn vv cn vv cv cF cfv c1st cfv c1st cfv vv cv cF cfv c2nd cfv
      caddc co cmpt vv cv vk cv wceq vv cv cF cfv c1st cfv c1st cfv vk cv cF
      cfv c1st cfv c1st cfv vv cv cF cfv c2nd cfv vk cv cF cfv c2nd cfv caddc
      vv cv vk cv wceq vv cv cF cfv c1st cfv vk cv cF cfv c1st cfv c1st vv cv
      vk cv wceq vv cv cF cfv vk cv cF cfv c1st vv cv vk cv wceq vv cv vk cv
      cF vv cv vk cv wceq id fveq2d fveq2d fveq2d vv cv vk cv wceq vv cv cF
      cfv vk cv cF cfv c2nd vv cv vk cv wceq vv cv vk cv cF vv cv vk cv wceq
      id fveq2d fveq2d oveq12d vv cn vv cv cF cfv c1st cfv c1st cfv vv cv cF
      cfv c2nd cfv caddc co cmpt eqid vk cv cF cfv c1st cfv c1st cfv vk cv cF
      cfv c2nd cfv caddc ovex fvmpt syl breq12d mpbird rmgoursinterval va cv
      vl cv vv cn vv cv cF cfv c1st cfv c1st cfv cmpt cfv vl cv vv cn vv cv cF
      cfv c1st cfv c1st cfv vv cv cF cfv c2nd cfv caddc co cmpt cfv cicc co
      wcel vl cn wral va cv vl cv cF cfv c1st cfv c1st cfv vl cv cF cfv c1st
      cfv c1st cfv vl cv cF cfv c2nd cfv caddc co cicc co wcel vl cn wral va
      cr va cv vl cv vv cn vv cv cF cfv c1st cfv c1st cfv cmpt cfv vl cv vv cn
      vv cv cF cfv c1st cfv c1st cfv vv cv cF cfv c2nd cfv caddc co cmpt cfv
      cicc co wcel va cv vl cv cF cfv c1st cfv c1st cfv vl cv cF cfv c1st cfv
      c1st cfv vl cv cF cfv c2nd cfv caddc co cicc co wcel vl cn vl cv cn wcel
      vl cv vv cn vv cv cF cfv c1st cfv c1st cfv cmpt cfv vl cv vv cn vv cv cF
      cfv c1st cfv c1st cfv vv cv cF cfv c2nd cfv caddc co cmpt cfv cicc co vl
      cv cF cfv c1st cfv c1st cfv vl cv cF cfv c1st cfv c1st cfv vl cv cF cfv
      c2nd cfv caddc co cicc co va cv vl cv cn wcel vl cv vv cn vv cv cF cfv
      c1st cfv c1st cfv cmpt cfv vl cv cF cfv c1st cfv c1st cfv vl cv vv cn vv
      cv cF cfv c1st cfv c1st cfv vv cv cF cfv c2nd cfv caddc co cmpt cfv vl
      cv cF cfv c1st cfv c1st cfv vl cv cF cfv c2nd cfv caddc co cicc vv vl cv
      vv cv cF cfv c1st cfv c1st cfv vl cv cF cfv c1st cfv c1st cfv cn vv cn
      vv cv cF cfv c1st cfv c1st cfv cmpt vv cv vl cv wceq vv cv cF cfv c1st
      cfv vl cv cF cfv c1st cfv c1st vv cv vl cv wceq vv cv cF cfv vl cv cF
      cfv c1st vv cv vl cv wceq vv cv vl cv cF vv cv vl cv wceq id fveq2d
      fveq2d fveq2d vv cn vv cv cF cfv c1st cfv c1st cfv cmpt eqid vl cv cF
      cfv c1st cfv c1st fvex fvmpt vv vl cv vv cv cF cfv c1st cfv c1st cfv vv
      cv cF cfv c2nd cfv caddc co vl cv cF cfv c1st cfv c1st cfv vl cv cF cfv
      c2nd cfv caddc co cn vv cn vv cv cF cfv c1st cfv c1st cfv vv cv cF cfv
      c2nd cfv caddc co cmpt vv cv vl cv wceq vv cv cF cfv c1st cfv c1st cfv
      vl cv cF cfv c1st cfv c1st cfv vv cv cF cfv c2nd cfv vl cv cF cfv c2nd
      cfv caddc vv cv vl cv wceq vv cv cF cfv c1st cfv vl cv cF cfv c1st cfv
      c1st vv cv vl cv wceq vv cv cF cfv vl cv cF cfv c1st vv cv vl cv wceq vv
      cv vl cv cF vv cv vl cv wceq id fveq2d fveq2d fveq2d vv cv vl cv wceq vv
      cv cF cfv vl cv cF cfv c2nd vv cv vl cv wceq vv cv vl cv cF vv cv vl cv
      wceq id fveq2d fveq2d oveq12d vv cn vv cv cF cfv c1st cfv c1st cfv vv cv
      cF cfv c2nd cfv caddc co cmpt eqid vl cv cF cfv c1st cfv c1st cfv vl cv
      cF cfv c2nd cfv caddc ovex fvmpt oveq12d eleq2d ralbiia rexbii sylib $.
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
      c1st cfv c2nd cfv vk cv cF cfv c1st cfv c2nd cfv cn vv cn vv cv cF cfv
      c1st cfv c2nd cfv cmpt vv cv vk cv wceq vv cv cF cfv c1st cfv vk cv cF
      cfv c1st cfv c2nd vv cv vk cv wceq vv cv cF cfv vk cv cF cfv c1st vv cv
      vk cv wceq vv cv vk cv cF vv cv vk cv wceq id fveq2d fveq2d fveq2d vv cn
      vv cv cF cfv c1st cfv c2nd cfv cmpt eqid vk cv cF cfv c1st cfv c2nd fvex
      fvmpt syl wph vk cv cn wcel wa vk cv cF cfv c1st cfv c1st cfv cr wcel vk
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
      simp2d eqeltrd wph vk cv cn wcel wa vk cv vv cn vv cv cF cfv c1st cfv
      c2nd cfv vv cv cF cfv c2nd cfv caddc co cmpt cfv vk cv cF cfv c1st cfv
      c2nd cfv vk cv cF cfv c2nd cfv caddc co cr wph vk cv cn wcel wa vk cv cn
      wcel vk cv vv cn vv cv cF cfv c1st cfv c2nd cfv vv cv cF cfv c2nd cfv
      caddc co cmpt cfv vk cv cF cfv c1st cfv c2nd cfv vk cv cF cfv c2nd cfv
      caddc co wceq wph vk cv cn wcel simpr vv vk cv vv cv cF cfv c1st cfv
      c2nd cfv vv cv cF cfv c2nd cfv caddc co vk cv cF cfv c1st cfv c2nd cfv
      vk cv cF cfv c2nd cfv caddc co cn vv cn vv cv cF cfv c1st cfv c2nd cfv
      vv cv cF cfv c2nd cfv caddc co cmpt vv cv vk cv wceq vv cv cF cfv c1st
      cfv c2nd cfv vk cv cF cfv c1st cfv c2nd cfv vv cv cF cfv c2nd cfv vk cv
      cF cfv c2nd cfv caddc vv cv vk cv wceq vv cv cF cfv c1st cfv vk cv cF
      cfv c1st cfv c2nd vv cv vk cv wceq vv cv cF cfv vk cv cF cfv c1st vv cv
      vk cv wceq vv cv vk cv cF vv cv vk cv wceq id fveq2d fveq2d fveq2d vv cv
      vk cv wceq vv cv cF cfv vk cv cF cfv c2nd vv cv vk cv wceq vv cv vk cv
      cF vv cv vk cv wceq id fveq2d fveq2d oveq12d vv cn vv cv cF cfv c1st cfv
      c2nd cfv vv cv cF cfv c2nd cfv caddc co cmpt eqid vk cv cF cfv c1st cfv
      c2nd cfv vk cv cF cfv c2nd cfv caddc ovex fvmpt syl wph vk cv cn wcel wa
      vk cv cF cfv c1st cfv c2nd cfv vk cv cF cfv c2nd cfv wph vk cv cn wcel
      wa vk cv cF cfv c1st cfv c1st cfv cr wcel vk cv cF cfv c1st cfv c2nd cfv
      cr wcel vk cv cF cfv c2nd cfv crp wcel wph vk cv cn wcel wa vn cF vk cv
      cW wph cn cr cr cxp crp cxp cW cin cF wf vn cv c1 caddc co cF cfv c2nd
      cfv vn cv cF cfv c2nd cfv c2 cdiv co wceq vn cv cF cfv c1st cfv c1st cfv
      vn cv c1 caddc co cF cfv c1st cfv c1st cfv cle wbr vn cv c1 caddc co cF
      cfv c1st cfv c1st cfv vn cv c1 caddc co cF cfv c2nd cfv caddc co vn cv
      cF cfv c1st cfv c1st cfv vn cv cF cfv c2nd cfv caddc co cle wbr wa vn cv
      cF cfv c1st cfv c2nd cfv vn cv c1 caddc co cF cfv c1st cfv c2nd cfv cle
      wbr vn cv c1 caddc co cF cfv c1st cfv c2nd cfv vn cv c1 caddc co cF cfv
      c2nd cfv caddc co vn cv cF cfv c1st cfv c2nd cfv vn cv cF cfv c2nd cfv
      caddc co cle wbr wa w3a vn cn wral wa vk cv cn wcel rmgoursaxisy.1
      adantr wph vk cv cn wcel simpr rmgoursattr simp2d wph vk cv cn wcel wa
      vk cv cF cfv c2nd cfv wph vk cv cn wcel wa vk cv cF cfv c1st cfv c1st
      cfv cr wcel vk cv cF cfv c1st cfv c2nd cfv cr wcel vk cv cF cfv c2nd cfv
      crp wcel wph vk cv cn wcel wa vn cF vk cv cW wph cn cr cr cxp crp cxp cW
      cin cF wf vn cv c1 caddc co cF cfv c2nd cfv vn cv cF cfv c2nd cfv c2
      cdiv co wceq vn cv cF cfv c1st cfv c1st cfv vn cv c1 caddc co cF cfv
      c1st cfv c1st cfv cle wbr vn cv c1 caddc co cF cfv c1st cfv c1st cfv vn
      cv c1 caddc co cF cfv c2nd cfv caddc co vn cv cF cfv c1st cfv c1st cfv
      vn cv cF cfv c2nd cfv caddc co cle wbr wa vn cv cF cfv c1st cfv c2nd cfv
      vn cv c1 caddc co cF cfv c1st cfv c2nd cfv cle wbr vn cv c1 caddc co cF
      cfv c1st cfv c2nd cfv vn cv c1 caddc co cF cfv c2nd cfv caddc co vn cv
      cF cfv c1st cfv c2nd cfv vn cv cF cfv c2nd cfv caddc co cle wbr wa w3a
      vn cn wral wa vk cv cn wcel rmgoursaxisy.1 adantr wph vk cv cn wcel
      simpr rmgoursattr simp3d rpred readdcld eqeltrd wph vk cv cn wcel wa vk
      cv vv cn vv cv cF cfv c1st cfv c2nd cfv cmpt cfv vk cv vv cn vv cv cF
      cfv c1st cfv c2nd cfv vv cv cF cfv c2nd cfv caddc co cmpt cfv cle wbr vk
      cv cF cfv c1st cfv c2nd cfv vk cv cF cfv c1st cfv c2nd cfv vk cv cF cfv
      c2nd cfv caddc co cle wbr wph vk cv cn wcel wa vk cv cF cfv c1st cfv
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
      wph vk cv cn wcel wa vk cv cF cfv c2nd cfv wph vk cv cn wcel wa vk cv cF
      cfv c1st cfv c1st cfv cr wcel vk cv cF cfv c1st cfv c2nd cfv cr wcel vk
      cv cF cfv c2nd cfv crp wcel wph vk cv cn wcel wa vn cF vk cv cW wph cn
      cr cr cxp crp cxp cW cin cF wf vn cv c1 caddc co cF cfv c2nd cfv vn cv
      cF cfv c2nd cfv c2 cdiv co wceq vn cv cF cfv c1st cfv c1st cfv vn cv c1
      caddc co cF cfv c1st cfv c1st cfv cle wbr vn cv c1 caddc co cF cfv c1st
      cfv c1st cfv vn cv c1 caddc co cF cfv c2nd cfv caddc co vn cv cF cfv
      c1st cfv c1st cfv vn cv cF cfv c2nd cfv caddc co cle wbr wa vn cv cF cfv
      c1st cfv c2nd cfv vn cv c1 caddc co cF cfv c1st cfv c2nd cfv cle wbr vn
      cv c1 caddc co cF cfv c1st cfv c2nd cfv vn cv c1 caddc co cF cfv c2nd
      cfv caddc co vn cv cF cfv c1st cfv c2nd cfv vn cv cF cfv c2nd cfv caddc
      co cle wbr wa w3a vn cn wral wa vk cv cn wcel rmgoursaxisy.1 adantr wph
      vk cv cn wcel simpr rmgoursattr simp3d rpred readdcld wph vk cv cn wcel
      wa vk cv cF cfv c1st cfv c2nd cfv vk cv cF cfv c2nd cfv wph vk cv cn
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
      rmgoursaxisy.1 adantr wph vk cv cn wcel simpr rmgoursattr simp2d wph vk
      cv cn wcel wa vk cv cF cfv c1st cfv c1st cfv cr wcel vk cv cF cfv c1st
      cfv c2nd cfv cr wcel vk cv cF cfv c2nd cfv crp wcel wph vk cv cn wcel wa
      vn cF vk cv cW wph cn cr cr cxp crp cxp cW cin cF wf vn cv c1 caddc co
      cF cfv c2nd cfv vn cv cF cfv c2nd cfv c2 cdiv co wceq vn cv cF cfv c1st
      cfv c1st cfv vn cv c1 caddc co cF cfv c1st cfv c1st cfv cle wbr vn cv c1
      caddc co cF cfv c1st cfv c1st cfv vn cv c1 caddc co cF cfv c2nd cfv
      caddc co vn cv cF cfv c1st cfv c1st cfv vn cv cF cfv c2nd cfv caddc co
      cle wbr wa vn cv cF cfv c1st cfv c2nd cfv vn cv c1 caddc co cF cfv c1st
      cfv c2nd cfv cle wbr vn cv c1 caddc co cF cfv c1st cfv c2nd cfv vn cv c1
      caddc co cF cfv c2nd cfv caddc co vn cv cF cfv c1st cfv c2nd cfv vn cv
      cF cfv c2nd cfv caddc co cle wbr wa w3a vn cn wral wa vk cv cn wcel
      rmgoursaxisy.1 adantr wph vk cv cn wcel simpr rmgoursattr simp3d
      ltaddrpd ltled wph vk cv cn wcel wa vk cv vv cn vv cv cF cfv c1st cfv
      c2nd cfv cmpt cfv vk cv cF cfv c1st cfv c2nd cfv vk cv vv cn vv cv cF
      cfv c1st cfv c2nd cfv vv cv cF cfv c2nd cfv caddc co cmpt cfv vk cv cF
      cfv c1st cfv c2nd cfv vk cv cF cfv c2nd cfv caddc co cle wph vk cv cn
      wcel wa vk cv cn wcel vk cv vv cn vv cv cF cfv c1st cfv c2nd cfv cmpt
      cfv vk cv cF cfv c1st cfv c2nd cfv wceq wph vk cv cn wcel simpr vv vk cv
      vv cv cF cfv c1st cfv c2nd cfv vk cv cF cfv c1st cfv c2nd cfv cn vv cn
      vv cv cF cfv c1st cfv c2nd cfv cmpt vv cv vk cv wceq vv cv cF cfv c1st
      cfv vk cv cF cfv c1st cfv c2nd vv cv vk cv wceq vv cv cF cfv vk cv cF
      cfv c1st vv cv vk cv wceq vv cv vk cv cF vv cv vk cv wceq id fveq2d
      fveq2d fveq2d vv cn vv cv cF cfv c1st cfv c2nd cfv cmpt eqid vk cv cF
      cfv c1st cfv c2nd fvex fvmpt syl wph vk cv cn wcel wa vk cv cn wcel vk
      cv vv cn vv cv cF cfv c1st cfv c2nd cfv vv cv cF cfv c2nd cfv caddc co
      cmpt cfv vk cv cF cfv c1st cfv c2nd cfv vk cv cF cfv c2nd cfv caddc co
      wceq wph vk cv cn wcel simpr vv vk cv vv cv cF cfv c1st cfv c2nd cfv vv
      cv cF cfv c2nd cfv caddc co vk cv cF cfv c1st cfv c2nd cfv vk cv cF cfv
      c2nd cfv caddc co cn vv cn vv cv cF cfv c1st cfv c2nd cfv vv cv cF cfv
      c2nd cfv caddc co cmpt vv cv vk cv wceq vv cv cF cfv c1st cfv c2nd cfv
      vk cv cF cfv c1st cfv c2nd cfv vv cv cF cfv c2nd cfv vk cv cF cfv c2nd
      cfv caddc vv cv vk cv wceq vv cv cF cfv c1st cfv vk cv cF cfv c1st cfv
      c2nd vv cv vk cv wceq vv cv cF cfv vk cv cF cfv c1st vv cv vk cv wceq vv
      cv vk cv cF vv cv vk cv wceq id fveq2d fveq2d fveq2d vv cv vk cv wceq vv
      cv cF cfv vk cv cF cfv c2nd vv cv vk cv wceq vv cv vk cv cF vv cv vk cv
      wceq id fveq2d fveq2d oveq12d vv cn vv cv cF cfv c1st cfv c2nd cfv vv cv
      cF cfv c2nd cfv caddc co cmpt eqid vk cv cF cfv c1st cfv c2nd cfv vk cv
      cF cfv c2nd cfv caddc ovex fvmpt syl breq12d mpbird wph vk cv cn wcel wa
      vk cv vv cn vv cv cF cfv c1st cfv c2nd cfv cmpt cfv vk cv c1 caddc co vv
      cn vv cv cF cfv c1st cfv c2nd cfv cmpt cfv cle wbr vk cv cF cfv c1st cfv
      c2nd cfv vk cv c1 caddc co cF cfv c1st cfv c2nd cfv cle wbr wph vk cv cn
      wcel wa vk cv cF cfv c1st cfv c2nd cfv vk cv c1 caddc co cF cfv c1st cfv
      c2nd cfv cle wbr vk cv c1 caddc co cF cfv c1st cfv c2nd cfv vk cv c1
      caddc co cF cfv c2nd cfv caddc co vk cv cF cfv c1st cfv c2nd cfv vk cv
      cF cfv c2nd cfv caddc co cle wbr wph vk cv cn wcel wa vk cv c1 caddc co
      cF cfv c2nd cfv vk cv cF cfv c2nd cfv c2 cdiv co wceq vk cv cF cfv c1st
      cfv c1st cfv vk cv c1 caddc co cF cfv c1st cfv c1st cfv cle wbr vk cv c1
      caddc co cF cfv c1st cfv c1st cfv vk cv c1 caddc co cF cfv c2nd cfv
      caddc co vk cv cF cfv c1st cfv c1st cfv vk cv cF cfv c2nd cfv caddc co
      cle wbr wa vk cv cF cfv c1st cfv c2nd cfv vk cv c1 caddc co cF cfv c1st
      cfv c2nd cfv cle wbr vk cv c1 caddc co cF cfv c1st cfv c2nd cfv vk cv c1
      caddc co cF cfv c2nd cfv caddc co vk cv cF cfv c1st cfv c2nd cfv vk cv
      cF cfv c2nd cfv caddc co cle wbr wa wph vk cv cn wcel wa vn cF vk cv cW
      wph cn cr cr cxp crp cxp cW cin cF wf vn cv c1 caddc co cF cfv c2nd cfv
      vn cv cF cfv c2nd cfv c2 cdiv co wceq vn cv cF cfv c1st cfv c1st cfv vn
      cv c1 caddc co cF cfv c1st cfv c1st cfv cle wbr vn cv c1 caddc co cF cfv
      c1st cfv c1st cfv vn cv c1 caddc co cF cfv c2nd cfv caddc co vn cv cF
      cfv c1st cfv c1st cfv vn cv cF cfv c2nd cfv caddc co cle wbr wa vn cv cF
      cfv c1st cfv c2nd cfv vn cv c1 caddc co cF cfv c1st cfv c2nd cfv cle wbr
      vn cv c1 caddc co cF cfv c1st cfv c2nd cfv vn cv c1 caddc co cF cfv c2nd
      cfv caddc co vn cv cF cfv c1st cfv c2nd cfv vn cv cF cfv c2nd cfv caddc
      co cle wbr wa w3a vn cn wral wa vk cv cn wcel rmgoursaxisy.1 adantr wph
      vk cv cn wcel simpr rmgoursatstep simp3d simpld wph vk cv cn wcel wa vk
      cv vv cn vv cv cF cfv c1st cfv c2nd cfv cmpt cfv vk cv cF cfv c1st cfv
      c2nd cfv vk cv c1 caddc co vv cn vv cv cF cfv c1st cfv c2nd cfv cmpt cfv
      vk cv c1 caddc co cF cfv c1st cfv c2nd cfv cle wph vk cv cn wcel wa vk
      cv cn wcel vk cv vv cn vv cv cF cfv c1st cfv c2nd cfv cmpt cfv vk cv cF
      cfv c1st cfv c2nd cfv wceq wph vk cv cn wcel simpr vv vk cv vv cv cF cfv
      c1st cfv c2nd cfv vk cv cF cfv c1st cfv c2nd cfv cn vv cn vv cv cF cfv
      c1st cfv c2nd cfv cmpt vv cv vk cv wceq vv cv cF cfv c1st cfv vk cv cF
      cfv c1st cfv c2nd vv cv vk cv wceq vv cv cF cfv vk cv cF cfv c1st vv cv
      vk cv wceq vv cv vk cv cF vv cv vk cv wceq id fveq2d fveq2d fveq2d vv cn
      vv cv cF cfv c1st cfv c2nd cfv cmpt eqid vk cv cF cfv c1st cfv c2nd fvex
      fvmpt syl wph vk cv cn wcel wa vk cv c1 caddc co cn wcel vk cv c1 caddc
      co vv cn vv cv cF cfv c1st cfv c2nd cfv cmpt cfv vk cv c1 caddc co cF
      cfv c1st cfv c2nd cfv wceq wph vk cv cn wcel wa vk cv wph vk cv cn wcel
      simpr peano2nnd vv vk cv c1 caddc co vv cv cF cfv c1st cfv c2nd cfv vk
      cv c1 caddc co cF cfv c1st cfv c2nd cfv cn vv cn vv cv cF cfv c1st cfv
      c2nd cfv cmpt vv cv vk cv c1 caddc co wceq vv cv cF cfv c1st cfv vk cv
      c1 caddc co cF cfv c1st cfv c2nd vv cv vk cv c1 caddc co wceq vv cv cF
      cfv vk cv c1 caddc co cF cfv c1st vv cv vk cv c1 caddc co wceq vv cv vk
      cv c1 caddc co cF vv cv vk cv c1 caddc co wceq id fveq2d fveq2d fveq2d
      vv cn vv cv cF cfv c1st cfv c2nd cfv cmpt eqid vk cv c1 caddc co cF cfv
      c1st cfv c2nd fvex fvmpt syl breq12d mpbird wph vk cv cn wcel wa vk cv
      c1 caddc co vv cn vv cv cF cfv c1st cfv c2nd cfv vv cv cF cfv c2nd cfv
      caddc co cmpt cfv vk cv vv cn vv cv cF cfv c1st cfv c2nd cfv vv cv cF
      cfv c2nd cfv caddc co cmpt cfv cle wbr vk cv c1 caddc co cF cfv c1st cfv
      c2nd cfv vk cv c1 caddc co cF cfv c2nd cfv caddc co vk cv cF cfv c1st
      cfv c2nd cfv vk cv cF cfv c2nd cfv caddc co cle wbr wph vk cv cn wcel wa
      vk cv cF cfv c1st cfv c2nd cfv vk cv c1 caddc co cF cfv c1st cfv c2nd
      cfv cle wbr vk cv c1 caddc co cF cfv c1st cfv c2nd cfv vk cv c1 caddc co
      cF cfv c2nd cfv caddc co vk cv cF cfv c1st cfv c2nd cfv vk cv cF cfv
      c2nd cfv caddc co cle wbr wph vk cv cn wcel wa vk cv c1 caddc co cF cfv
      c2nd cfv vk cv cF cfv c2nd cfv c2 cdiv co wceq vk cv cF cfv c1st cfv
      c1st cfv vk cv c1 caddc co cF cfv c1st cfv c1st cfv cle wbr vk cv c1
      caddc co cF cfv c1st cfv c1st cfv vk cv c1 caddc co cF cfv c2nd cfv
      caddc co vk cv cF cfv c1st cfv c1st cfv vk cv cF cfv c2nd cfv caddc co
      cle wbr wa vk cv cF cfv c1st cfv c2nd cfv vk cv c1 caddc co cF cfv c1st
      cfv c2nd cfv cle wbr vk cv c1 caddc co cF cfv c1st cfv c2nd cfv vk cv c1
      caddc co cF cfv c2nd cfv caddc co vk cv cF cfv c1st cfv c2nd cfv vk cv
      cF cfv c2nd cfv caddc co cle wbr wa wph vk cv cn wcel wa vn cF vk cv cW
      wph cn cr cr cxp crp cxp cW cin cF wf vn cv c1 caddc co cF cfv c2nd cfv
      vn cv cF cfv c2nd cfv c2 cdiv co wceq vn cv cF cfv c1st cfv c1st cfv vn
      cv c1 caddc co cF cfv c1st cfv c1st cfv cle wbr vn cv c1 caddc co cF cfv
      c1st cfv c1st cfv vn cv c1 caddc co cF cfv c2nd cfv caddc co vn cv cF
      cfv c1st cfv c1st cfv vn cv cF cfv c2nd cfv caddc co cle wbr wa vn cv cF
      cfv c1st cfv c2nd cfv vn cv c1 caddc co cF cfv c1st cfv c2nd cfv cle wbr
      vn cv c1 caddc co cF cfv c1st cfv c2nd cfv vn cv c1 caddc co cF cfv c2nd
      cfv caddc co vn cv cF cfv c1st cfv c2nd cfv vn cv cF cfv c2nd cfv caddc
      co cle wbr wa w3a vn cn wral wa vk cv cn wcel rmgoursaxisy.1 adantr wph
      vk cv cn wcel simpr rmgoursatstep simp3d simprd wph vk cv cn wcel wa vk
      cv c1 caddc co vv cn vv cv cF cfv c1st cfv c2nd cfv vv cv cF cfv c2nd
      cfv caddc co cmpt cfv vk cv c1 caddc co cF cfv c1st cfv c2nd cfv vk cv
      c1 caddc co cF cfv c2nd cfv caddc co vk cv vv cn vv cv cF cfv c1st cfv
      c2nd cfv vv cv cF cfv c2nd cfv caddc co cmpt cfv vk cv cF cfv c1st cfv
      c2nd cfv vk cv cF cfv c2nd cfv caddc co cle wph vk cv cn wcel wa vk cv
      c1 caddc co cn wcel vk cv c1 caddc co vv cn vv cv cF cfv c1st cfv c2nd
      cfv vv cv cF cfv c2nd cfv caddc co cmpt cfv vk cv c1 caddc co cF cfv
      c1st cfv c2nd cfv vk cv c1 caddc co cF cfv c2nd cfv caddc co wceq wph vk
      cv cn wcel wa vk cv wph vk cv cn wcel simpr peano2nnd vv vk cv c1 caddc
      co vv cv cF cfv c1st cfv c2nd cfv vv cv cF cfv c2nd cfv caddc co vk cv
      c1 caddc co cF cfv c1st cfv c2nd cfv vk cv c1 caddc co cF cfv c2nd cfv
      caddc co cn vv cn vv cv cF cfv c1st cfv c2nd cfv vv cv cF cfv c2nd cfv
      caddc co cmpt vv cv vk cv c1 caddc co wceq vv cv cF cfv c1st cfv c2nd
      cfv vk cv c1 caddc co cF cfv c1st cfv c2nd cfv vv cv cF cfv c2nd cfv vk
      cv c1 caddc co cF cfv c2nd cfv caddc vv cv vk cv c1 caddc co wceq vv cv
      cF cfv c1st cfv vk cv c1 caddc co cF cfv c1st cfv c2nd vv cv vk cv c1
      caddc co wceq vv cv cF cfv vk cv c1 caddc co cF cfv c1st vv cv vk cv c1
      caddc co wceq vv cv vk cv c1 caddc co cF vv cv vk cv c1 caddc co wceq id
      fveq2d fveq2d fveq2d vv cv vk cv c1 caddc co wceq vv cv cF cfv vk cv c1
      caddc co cF cfv c2nd vv cv vk cv c1 caddc co wceq vv cv vk cv c1 caddc
      co cF vv cv vk cv c1 caddc co wceq id fveq2d fveq2d oveq12d vv cn vv cv
      cF cfv c1st cfv c2nd cfv vv cv cF cfv c2nd cfv caddc co cmpt eqid vk cv
      c1 caddc co cF cfv c1st cfv c2nd cfv vk cv c1 caddc co cF cfv c2nd cfv
      caddc ovex fvmpt syl wph vk cv cn wcel wa vk cv cn wcel vk cv vv cn vv
      cv cF cfv c1st cfv c2nd cfv vv cv cF cfv c2nd cfv caddc co cmpt cfv vk
      cv cF cfv c1st cfv c2nd cfv vk cv cF cfv c2nd cfv caddc co wceq wph vk
      cv cn wcel simpr vv vk cv vv cv cF cfv c1st cfv c2nd cfv vv cv cF cfv
      c2nd cfv caddc co vk cv cF cfv c1st cfv c2nd cfv vk cv cF cfv c2nd cfv
      caddc co cn vv cn vv cv cF cfv c1st cfv c2nd cfv vv cv cF cfv c2nd cfv
      caddc co cmpt vv cv vk cv wceq vv cv cF cfv c1st cfv c2nd cfv vk cv cF
      cfv c1st cfv c2nd cfv vv cv cF cfv c2nd cfv vk cv cF cfv c2nd cfv caddc
      vv cv vk cv wceq vv cv cF cfv c1st cfv vk cv cF cfv c1st cfv c2nd vv cv
      vk cv wceq vv cv cF cfv vk cv cF cfv c1st vv cv vk cv wceq vv cv vk cv
      cF vv cv vk cv wceq id fveq2d fveq2d fveq2d vv cv vk cv wceq vv cv cF
      cfv vk cv cF cfv c2nd vv cv vk cv wceq vv cv vk cv cF vv cv vk cv wceq
      id fveq2d fveq2d oveq12d vv cn vv cv cF cfv c1st cfv c2nd cfv vv cv cF
      cfv c2nd cfv caddc co cmpt eqid vk cv cF cfv c1st cfv c2nd cfv vk cv cF
      cfv c2nd cfv caddc ovex fvmpt syl breq12d mpbird rmgoursinterval va cv
      vl cv vv cn vv cv cF cfv c1st cfv c2nd cfv cmpt cfv vl cv vv cn vv cv cF
      cfv c1st cfv c2nd cfv vv cv cF cfv c2nd cfv caddc co cmpt cfv cicc co
      wcel vl cn wral va cv vl cv cF cfv c1st cfv c2nd cfv vl cv cF cfv c1st
      cfv c2nd cfv vl cv cF cfv c2nd cfv caddc co cicc co wcel vl cn wral va
      cr va cv vl cv vv cn vv cv cF cfv c1st cfv c2nd cfv cmpt cfv vl cv vv cn
      vv cv cF cfv c1st cfv c2nd cfv vv cv cF cfv c2nd cfv caddc co cmpt cfv
      cicc co wcel va cv vl cv cF cfv c1st cfv c2nd cfv vl cv cF cfv c1st cfv
      c2nd cfv vl cv cF cfv c2nd cfv caddc co cicc co wcel vl cn vl cv cn wcel
      vl cv vv cn vv cv cF cfv c1st cfv c2nd cfv cmpt cfv vl cv vv cn vv cv cF
      cfv c1st cfv c2nd cfv vv cv cF cfv c2nd cfv caddc co cmpt cfv cicc co vl
      cv cF cfv c1st cfv c2nd cfv vl cv cF cfv c1st cfv c2nd cfv vl cv cF cfv
      c2nd cfv caddc co cicc co va cv vl cv cn wcel vl cv vv cn vv cv cF cfv
      c1st cfv c2nd cfv cmpt cfv vl cv cF cfv c1st cfv c2nd cfv vl cv vv cn vv
      cv cF cfv c1st cfv c2nd cfv vv cv cF cfv c2nd cfv caddc co cmpt cfv vl
      cv cF cfv c1st cfv c2nd cfv vl cv cF cfv c2nd cfv caddc co cicc vv vl cv
      vv cv cF cfv c1st cfv c2nd cfv vl cv cF cfv c1st cfv c2nd cfv cn vv cn
      vv cv cF cfv c1st cfv c2nd cfv cmpt vv cv vl cv wceq vv cv cF cfv c1st
      cfv vl cv cF cfv c1st cfv c2nd vv cv vl cv wceq vv cv cF cfv vl cv cF
      cfv c1st vv cv vl cv wceq vv cv vl cv cF vv cv vl cv wceq id fveq2d
      fveq2d fveq2d vv cn vv cv cF cfv c1st cfv c2nd cfv cmpt eqid vl cv cF
      cfv c1st cfv c2nd fvex fvmpt vv vl cv vv cv cF cfv c1st cfv c2nd cfv vv
      cv cF cfv c2nd cfv caddc co vl cv cF cfv c1st cfv c2nd cfv vl cv cF cfv
      c2nd cfv caddc co cn vv cn vv cv cF cfv c1st cfv c2nd cfv vv cv cF cfv
      c2nd cfv caddc co cmpt vv cv vl cv wceq vv cv cF cfv c1st cfv c2nd cfv
      vl cv cF cfv c1st cfv c2nd cfv vv cv cF cfv c2nd cfv vl cv cF cfv c2nd
      cfv caddc vv cv vl cv wceq vv cv cF cfv c1st cfv vl cv cF cfv c1st cfv
      c2nd vv cv vl cv wceq vv cv cF cfv vl cv cF cfv c1st vv cv vl cv wceq vv
      cv vl cv cF vv cv vl cv wceq id fveq2d fveq2d fveq2d vv cv vl cv wceq vv
      cv cF cfv vl cv cF cfv c2nd vv cv vl cv wceq vv cv vl cv cF vv cv vl cv
      wceq id fveq2d fveq2d oveq12d vv cn vv cv cF cfv c1st cfv c2nd cfv vv cv
      cF cfv c2nd cfv caddc co cmpt eqid vl cv cF cfv c1st cfv c2nd cfv vl cv
      cF cfv c2nd cfv caddc ovex fvmpt oveq12d eleq2d ralbiia rexbii sylib $.
$}
