// #Sireum #Logika

import org.sireum._

//"Unit" is like a void return type
def makeFirstZero(seq: ZS): Unit = {
  Contract(
    Requires(seq.size > 0),
    Modifies(seq),
    Ensures(
      //describe how seq changes
      seq(0) == 0,
      //"In" is the sequence at the beginning of the function call
      //just "seq" is the sequence at the end of the function call
      All(1 until seq.size) (k => seq(k) == In(seq)(k) )
    )
  )

  //how would we write the function contract?
    //what do we want to require of seq?
    //how can we describe how seq will change?

  //what should the code do?
  seq(0) = 0
}

///// Test code ///////////

var nums: ZS = ZS(1,2,3)
makeFirstZero(nums)

//---> what should we assert?
assert(nums == ZS(0,2,3))