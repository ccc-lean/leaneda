
module tb;
  logic clk = 0;
  logic rst, en;
  logic [7:0] cnt_out;
  integer i;
  integer expected;

  counter8 dut (.clk(clk), .rst(rst), .en(en), .cnt_out(cnt_out));

  always #5 clk = ~clk;

  initial begin
    rst = 1; en = 0;
    @(negedge clk);
    for (i = 0; i < 6; i = i + 1) begin
      case (i)
        0: begin rst = 1; en = 0; end
        1: begin rst = 0; en = 1; end
        2: begin rst = 0; en = 1; end
        3: begin rst = 0; en = 1; end
        4: begin rst = 0; en = 0; end
        5: begin rst = 0; en = 0; end
      endcase
      @(negedge clk);
      $display("%0d %0d %0d", rst, en, cnt_out);
    end
    $finish;
  end
endmodule
