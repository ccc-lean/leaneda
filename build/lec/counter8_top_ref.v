module counter8_top_ref (
  input wire clk,
  input wire rst,
  input wire [1-1:0] en,
  output wire [8-1:0] cnt_out
);
  reg [8-1:0] u0_cnt;
  always @(posedge clk) begin
    if (rst) u0_cnt <= 8'd0;
    else if (en) u0_cnt <= u0_next_cnt;
  end
  wire [8-1:0] w__0;
  assign w__0 = u0_cnt + 8'd1;
  wire [8-1:0] u0_next_cnt;
  assign u0_next_cnt = w__0;
  assign cnt_out = u0_cnt;
endmodule
